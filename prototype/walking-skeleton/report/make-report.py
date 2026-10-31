#!/usr/bin/env python3
"""PROTOTYPE: render report/report.html (self-contained) from report/data/ captured by run-demo.sh."""
import html, json, re, pathlib, datetime

root = pathlib.Path(__file__).resolve().parent.parent
data = root / "report" / "data"
samples = [
    ("Clamp.Passing", "Passing", "A correct Clamp with two postconditions, plus ClampPercent, which calls it."),
    ("Clamp.Failing", "Failing", "Four deliberate mistakes: a real bug, a bug only a stronger contract catches, a missing precondition, and overflow."),
    ("Unsupported", "Unsupported", "A loop, which is outside the walking-skeleton subset."),
]
diag_rx = re.compile(r"^(?P<file>[^(]+)\((?P<l>\d+),(?P<c>\d+),(?P<el>\d+),(?P<ec>\d+)\): error (?P<code>LV\d+): (?P<msg>.*)$")

def esc(s): return html.escape(s, quote=False)

def code_block(text, diags=None, lang=""):
    diags = diags or {}
    rows = []
    for i, line in enumerate(text.rstrip("\n").split("\n"), 1):
        mark = " has-diag" if i in diags else ""
        rows.append(f'<div class="ln{mark}"><span class="no">{i}</span><span class="src">{esc(line) or " "}</span></div>')
        for d in diags.get(i, []):
            rows.append(f'<div class="diag"><span class="code">{d["code"]}</span> {esc(d["msg"])}</div>')
    return f'<div class="code {lang}">{"".join(rows)}</div>'

def grind_excerpt(log, theorem_line):
    lines = log.split("\n")
    for i, l in enumerate(lines):
        if l.startswith(f"error: Generated.lean:{theorem_line}:"):
            out = []
            for l2 in lines[i:i + 40]:
                if out and l2.startswith("error:"): break
                out.append(l2)
            return "\n".join(out)
    return None

sections, tabs = [], []
for idx, (proj, label, blurb) in enumerate(samples):
    src = (root / "samples" / proj / "MathUtil.cs").read_text()
    build = (data / f"{proj}.build.txt").read_text() if (data / f"{proj}.build.txt").exists() else ""
    secs = float((data / f"{proj}.seconds.txt").read_text()) if (data / f"{proj}.seconds.txt").exists() else 0
    diags, summary = {}, []
    for line in build.splitlines():
        m = diag_rx.match(line.strip())
        if m:
            msg = re.sub(r"\[Lean: ([^;]+);.*\]$", r"[Lean: \1]", m["msg"])
            diags.setdefault(int(m["l"]), []).append({"code": m["code"], "msg": msg})
        elif "leanverify:" in line:
            summary.append(line.strip())
    status = "pass" if not diags else "fail"
    body = [f'<p class="blurb">{esc(blurb)}</p>',
            f'<p class="summary {status}">{esc(" ".join(summary)) or ("error: " + str(sum(len(v) for v in diags.values())) + " diagnostic(s)")}'
            f' <span class="muted">· clean <code>dotnet build</code> {secs:.1f}s</span></p>',
            '<div class="cols"><div><h3>C# source, with the diagnostics <code>dotnet build</code> reported on each line</h3>',
            code_block(src, diags, "cs"), '</div>']
    lean_path = data / f"{proj}.lean"
    if lean_path.exists():
        body += ['<div><h3>Generated Lean (<code>obj/…/leanverify/lean/Generated.lean</code>)</h3>',
                 code_block(lean_path.read_text(), lang="lean"), '</div>']
    else:
        body += ['<div><h3>Generated Lean</h3><p class="muted">None: translation stopped at the first construct outside the subset, so Lean never ran.</p></div>']
    body.append('</div>')
    smap = data / f"{proj}.sourcemap.json"
    log = data / f"{proj}.lake.log"
    if status == "fail" and smap.exists() and log.exists():
        sm = json.loads(smap.read_text())
        inc = next((o for o in sm["obligations"] if o["LeanName"].endswith("Increment.ensures_Grows")), None)
        if inc:
            # the failing tactic is on the theorem's last line
            ex = grind_excerpt(log.read_text(), inc["leanLines"][1])
            if ex:
                body += ['<h3>What Lean actually said about <code>Increment</code> (first 40 lines of '
                         f'{len(log.read_text().splitlines())} in <code>lake.log</code>)</h3>',
                         '<p class="muted">The counterexample is <code>x = int.MaxValue</code>, but it is buried in BitVec/toNat '
                         'facts. This is why the diagnostic only says "`grind` failed".</p>',
                         code_block(ex, lang="log")]
    tabs.append(f'<button class="tab{" active" if idx == 0 else ""}" data-t="t{idx}">{label}'
                f' <span class="pill {status}">{"✓" if status == "pass" else "✗"}</span></button>')
    sections.append(f'<section id="t{idx}" class="panel{" active" if idx == 0 else ""}">{"".join(body)}</section>')

findings = [
    ("The pipeline works end to end, at a cost of about a second.",
     "MSBuild target after <code>CoreCompile</code> → <code>@(CscCommandLineArgs)</code> written to an rsp file → "
     "<code>leanverify</code> rebuilds the exact <code>Compilation</code> → <code>IOperation</code> translation → a Lake project in "
     "<code>obj/</code> → <code>lake build</code> → canonical <code>file(l,c,el,ec): error LV0001</code> lines → real "
     "<code>dotnet build</code> errors, and the build exits 1. A plain <code>Exec</code> with <code>IgnoreExitCode</code> was enough; "
     "the skeleton didn't need a <code>ToolTask</code>. Lean adds about 1 s for small files, and an up-to-date rebuild still re-runs it, "
     "because there is no stamp yet."),
    ("Mapping per obligation needs no column arithmetic.",
     "Each theorem records its Lean line range and the C# span of its <code>[Ensures]</code> attribute, so a Lean error anywhere "
     "inside a theorem lands on the right attribute. Errors inside a <code>def</code> map to the method as LV0003, a translator bug. "
     "The 0-based vs 1-based column issue only matters for future finer-grained mapping."),
    ("<b>Surprise: the swapped-branches bug passed two of its contracts.</b>",
     "<code>ClampSwapped</code> returns <code>lo</code> when <code>x &gt; hi</code>. <code>InRange</code> and "
     "<code>IdentityWhenInRange</code> both still hold, because <code>lo</code> is in range. Only a third contract, "
     "<code>AtTopWhenAbove</code>, caught it. A proof is only as good as its contract. Weak contracts are the main way this tool "
     "will give false confidence, so <b>contract-strength checking</b> (mutate the verified method and confirm some obligation "
     "fails) has moved into the map's fog."),
    ("Failure output is the weakest link.",
     "The four failures produced a <code>lake.log</code> of about 1,200 lines of <code>grind</code> diagnostics in "
     "<code>BitVec</code>/<code>toNat</code> terms, so the C# diagnostic can only say \"`grind` failed\". A counterexample "
     "(<code>x = 2147483647</code>) would say everything. This is concrete input for <b>Mapping Lean failures back to C# "
     "diagnostics and proof stubs</b>."),
    ("Scraping Lake's text output is brittle.",
     "Lean's errors come out as <code>error: Generated.lean:45:12: msg</code>, not as the <code>file:l:c: error:</code> the research "
     "expected, and the first regex missed them all. Lake already calls <code>lean --json</code> internally. The real tool should "
     "consume structured messages, not text."),
    ("One generic tactic proved everything true here.",
     "<code>simp only [all defs] at *; repeat' split; all_goals grind</code> proved both Clamp contracts and the caller "
     "<code>ClampPercent</code> by unfolding <code>Clamp</code>. Contract predicates translate to <code>Bool</code> with "
     "<code>decide</code>, and <code>Requires</code> becomes <code>h : … = true</code> hypotheses. That's fine for "
     "<code>grind</code>, but it may not scale; that's for <b>What the generated Lean looks like</b>."),
    ("The MSBuild traps the research predicted were real.",
     "<code>IntermediateOutputPath</code> isn't final when a <code>.targets</code> file imported from the csproj is evaluated. The "
     "first run wrote to the wrong directory, so the property has to be resolved inside the target. The rsp is rewritten only when "
     "<code>@(CscCommandLineArgs)</code> is non-empty, which handles the case where <code>CoreCompile</code> is skipped as up to date."),
    ("The skeleton deliberately skipped these.",
     "No <code>Result</code> monad (so <code>/</code>, <code>%</code> and <code>checked</code> are rejected), no loops, no "
     "generators loaded into the rebuilt <code>Compilation</code>, no analyzer, no incremental stamp. Translation also stops at the "
     "first unsupported construct instead of reporting them all, which is the analyzer's job. Translating <code>if</code> without an "
     "<code>else</code> duplicates the code after it, which could blow up exponentially on long methods."),
]
findings_html = "".join(f"<li><p class='ft'>{t}</p><p>{b}</p></li>" for t, b in findings)

page = f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>LeanVerify walking skeleton</title>
<style>
:root {{ --bg:#fbfaf8; --fg:#1d1d1f; --muted:#6b6b70; --line:#e6e3de; --pass:#1f7a4d; --fail:#b3261e; --card:#fff; --code:#f6f4f0; }}
@media (prefers-color-scheme: dark) {{ :root {{ --bg:#16161a; --fg:#e8e6e3; --muted:#9a9aa2; --line:#2c2c33; --pass:#5cc08a; --fail:#ff8a80; --card:#1d1d22; --code:#202027; }} }}
* {{ box-sizing:border-box }} body {{ margin:0; font:15px/1.55 system-ui,-apple-system,Segoe UI,sans-serif; background:var(--bg); color:var(--fg) }}
main {{ max-width:1400px; margin:0 auto; padding:28px 20px 60px }}
h1 {{ font-size:24px; margin:0 0 4px }} h2 {{ font-size:18px; margin:32px 0 10px }} h3 {{ font-size:13px; font-weight:600; color:var(--muted); margin:16px 0 6px }}
.muted {{ color:var(--muted) }} code {{ font:12.5px ui-monospace,SFMono-Regular,Menlo,monospace; background:var(--code); padding:1px 4px; border-radius:4px }}
.card {{ background:var(--card); border:1px solid var(--line); border-radius:10px; padding:16px 20px }}
.verdict {{ border-left:4px solid var(--pass) }}
.pipeline {{ display:flex; flex-wrap:wrap; gap:6px; align-items:center; margin:12px 0 }} .pipeline span.step {{ background:var(--code); border:1px solid var(--line); border-radius:6px; padding:4px 8px; font-size:13px }}
.tabs {{ display:flex; gap:6px; margin-top:10px; flex-wrap:wrap }} .tab {{ font:inherit; border:1px solid var(--line); background:var(--card); color:var(--fg); padding:6px 12px; border-radius:8px; cursor:pointer }}
.tab.active {{ border-color:var(--fg) }} .pill {{ font-size:12px; padding:0 6px; border-radius:10px }} .pill.pass {{ color:var(--pass) }} .pill.fail {{ color:var(--fail) }}
.panel {{ display:none; margin-top:12px }} .panel.active {{ display:block }}
.summary.pass {{ color:var(--pass) }} .summary.fail {{ color:var(--fail) }}
.cols {{ display:grid; grid-template-columns:1fr 1fr; gap:16px }} @media (max-width:1000px) {{ .cols {{ grid-template-columns:1fr }} }}
.code {{ background:var(--code); border:1px solid var(--line); border-radius:8px; padding:8px 0; overflow-x:auto; font:12.5px/1.5 ui-monospace,SFMono-Regular,Menlo,monospace }}
.ln {{ display:flex; white-space:pre }} .ln .no {{ width:3.2em; text-align:right; padding-right:10px; color:var(--muted); user-select:none; flex:none }}
.ln.has-diag {{ background:color-mix(in srgb, var(--fail) 12%, transparent) }}
.diag {{ margin:2px 10px 6px 3.2em; padding:4px 8px; border-left:3px solid var(--fail); color:var(--fail); white-space:normal; font-size:12px }} .diag .code {{ all:unset; font-weight:700 }}
ol.findings li {{ margin-bottom:10px }} ol.findings p {{ margin:2px 0 }} .ft {{ font-weight:600 }}
</style></head><body><main>
<p class="muted">PROTOTYPE · wayfinder ticket <b>Walking skeleton: <code>Clamp</code> end to end</b> · branch <code>prototype/walking-skeleton</code> · generated {datetime.date.today().isoformat()}</p>
<h1>LeanVerify walking skeleton</h1>
<p>Question: can one verified method go all the way from <code>[LeanVerify]</code> through Roslyn, generated <code>.lean</code> and <code>lake build</code>,
and come back as a C# diagnostic on the contract's location? What does the cheapest real pipeline look like, and which risks does it expose?</p>
<div class="card verdict"><b>Verdict: yes.</b> The pipeline works under <code>dotnet build</code> in about a second of Lean time per project. Failed
contracts become clickable <code>error LV0001</code>s on the <code>[Ensures]</code> attribute, and unsupported code becomes <code>LV0002</code> at the
construct. The riskiest parts turned out to be the <b>user experience</b> (unreadable failures, contracts too weak to catch bugs), not the plumbing.</div>
<div class="pipeline"><span class="step">[LeanVerify] C#</span>→<span class="step">CoreCompile</span>→<span class="step">@(CscCommandLineArgs) → csc.rsp</span>→<span class="step">leanverify: rebuild Compilation</span>→<span class="step">IOperation → Lean defs + theorems</span>→<span class="step">lake build (obj/)</span>→<span class="step">source map</span>→<span class="step">file(l,c): error LVxxxx</span></div>
<h2>Samples</h2>
<p class="muted">Each tab is a separate csproj built from clean with <code>dotnet build</code>. Red lines are where MSBuild placed the errors.</p>
<div class="tabs">{"".join(tabs)}</div>
{"".join(sections)}
<h2>What the skeleton taught us</h2>
<ol class="findings">{findings_html}</ol>
<h2>Try it</h2>
<div class="card"><code>git checkout prototype/walking-skeleton &amp;&amp; prototype/walking-skeleton/run-demo.sh</code> rebuilds everything and regenerates this page.
To try a single project, run <code>dotnet build prototype/walking-skeleton/samples/Clamp.Failing</code>.</div>
</main>
<script>
document.querySelectorAll('.tab').forEach(b => b.onclick = () => {{
  document.querySelectorAll('.tab,.panel').forEach(e => e.classList.remove('active'));
  b.classList.add('active'); document.getElementById(b.dataset.t).classList.add('active');
}});
</script></body></html>"""
(root / "report" / "report.html").write_text(page)
print(f"wrote {root / 'report' / 'report.html'}")
