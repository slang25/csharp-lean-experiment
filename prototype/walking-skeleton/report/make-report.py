#!/usr/bin/env python3
"""PROTOTYPE: render report/report.html (self-contained) from report/data/ captured by run-demo.sh."""
import html, json, re, pathlib, datetime

root = pathlib.Path(__file__).resolve().parent.parent
data = root / "report" / "data"
samples = [
    ("Clamp.Passing", "Passing", "MathUtil.cs", 1, "A correct Clamp with two postconditions, plus ClampPercent, which calls it. (Phase 2 adds a fourth obligation: Clamp's precondition at ClampPercent's call.)"),
    ("Clamp.Failing", "Failing", "MathUtil.cs", 1, "Four deliberate mistakes: a real bug, a bug only a stronger contract catches, a missing precondition, and overflow."),
    ("Unsupported", "Unsupported", "MathUtil.cs", 1, "A loop, which is outside the walking-skeleton subset."),
    ("Phase2.Proven", "Proven", "Shapes.cs", 2, "Division, checked arithmetic, a switch expression, recursion with Decreases, records with `with` and ==, and a caller that must meet a callee's precondition. Everything here should prove."),
    ("Phase2.Caught", "Caught", "Shapes.cs", 2, "One deliberate bug per method. Every one should be reported at the right C# span, most with a counterexample."),
    ("Finance.Proven", "Finance: proven", "Billing.cs", 3, "Rounding to cents, tiered fees, exact sums, capped refunds, VAT, a three-way bill split whose parts always add back up, and an average that never divides by zero."),
    ("Finance.Caught", "Finance: caught", "Billing.cs", 3, "Six realistic money bugs: a split that loses a cent, an empty-basket average, banker's rounding, VAT overflow on unbounded input, (int) overflow."),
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

sections, tabs = {1: [], 2: [], 3: []}, {1: [], 2: [], 3: []}
for idx, (proj, label, srcfile, phase, blurb) in enumerate(samples):
    src = (root / "samples" / proj / srcfile).read_text()
    build = (data / f"{proj}.build.txt").read_text() if (data / f"{proj}.build.txt").exists() else ""
    secs = float((data / f"{proj}.seconds.txt").read_text()) if (data / f"{proj}.seconds.txt").exists() else 0
    diags, summary = {}, []
    for line in build.splitlines():
        m = diag_rx.match(line.strip())
        if m:
            msg = re.sub(r"\[Lean: ([^;]+);.*\]$", r"[Lean: \1]", m["msg"])
            msg = re.sub(r": \(deterministic\) timeout at `whnf`.*?(\[Lean)", r": timed out \1", msg)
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
    first = not tabs[phase]
    tabs[phase].append(f'<button class="tab{" active" if first else ""}" data-t="t{idx}" data-g="g{phase}">{label}'
                f' <span class="pill {status}">{"✓" if status == "pass" else "✗"}</span></button>')
    sections[phase].append(f'<section id="t{idx}" class="panel g{phase}{" active" if first else ""}">{"".join(body)}</section>')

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
     "diagnostics and proof stubs</b>. <i>Phase 2 update: diagnostics now include possible counterexamples (see above).</i>"),
    ("Scraping Lake's text output is brittle.",
     "Lean's errors come out as <code>error: Generated.lean:45:12: msg</code>, not as the <code>file:l:c: error:</code> the research "
     "expected, and the first regex missed them all. Lake already calls <code>lean --json</code> internally. The real tool should "
     "consume structured messages, not text."),
    ("One generic tactic proved everything true here.",
     "<code>simp only [all defs] at *; repeat' split; all_goals grind</code> proved both Clamp contracts and the caller "
     "<code>ClampPercent</code> by unfolding <code>Clamp</code>. Contract predicates translate to <code>Bool</code> with "
     "<code>decide</code>, and <code>Requires</code> becomes <code>h : … = true</code> hypotheses. That's fine for "
     "<code>grind</code>, but it may not scale; that's for <b>What the generated Lean looks like</b> · <b>Faithful <code>decimal</code> in Lean, with proof automation</b>."),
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

findings2 = [
    ("Shape: one plain <code>def</code> per method, returning <code>Result T := Except Fault T</code>, written in do-notation.",
     "Each expression is flattened so that anything which can throw gets its own <code>let tN ← …</code> line with a numbered "
     "<b>site</b>: <code>I32.div a b 3</code>, <code>I32.checkedAdd a b 4</code>, <code>fault .switchNoMatch 5</code>. Unchecked "
     "<code>+ - *</code> stay pure and wrap. The <code>Fault</code> records <i>which</i> site threw, so absence of runtime errors "
     "becomes one small theorem per site and kind: <code>M args ≠ .error ⟨.divideByZero, 3⟩</code>. A failure points at the exact "
     "<code>/</code> in the C#, not at the method. <code>/</code> gets two obligations, divide-by-zero and "
     "<code>MinValue / -1</code>."),
    ("Preconditions are ghost checks at call sites.",
     "<code>Contract.Requires</code> becomes a <code>M.requires</code> def. A call to a method that has one becomes "
     "<code>callWithPre (G.requires args) site (fun h =&gt; G args)</code>, a fault that can never happen once its obligation is "
     "proven. This gives the caller's precondition obligation (LV0007) for free. Because the check passes its proof <code>h</code> "
     "to the call, the <b>callee's precondition is also in scope for termination</b>, which is exactly what <code>SumTo</code> needed."),
    ("One generic tactic, <code>lv_auto</code>, proved all 16 true obligations, in about 1.6 s for 12 of them.",
     "Unfold the defs involved, split every <code>if</code>/<code>match</code>, rewrite fixed-width comparisons into "
     "<code>toInt</code> form, then <code>grind</code> with the <code>BitVec</code> overflow predicates unfolded. Recursive methods "
     "get <code>fun_induction</code> first, using Lean's generated functional induction principle. Records are "
     "<code>@[ext, grind ext]</code> structures, so <code>grind</code> proves C# record value equality field by field."),
    ("Recursive postconditions must be inductive, exactly like loop invariants.",
     "<code>SumTo</code> with <code>result ≥ 0</code> is <i>true</i> but can't be proven: the induction hypothesis doesn't rule "
     "out <code>n + SumTo(n-1)</code> overflowing. <code>0 ≤ result ≤ n * 1000</code> proves instantly. Users will need to learn "
     "to strengthen contracts. That's evidence for <b>Translating loops and invariants into recursion and obligations</b>, and "
     "for showing \"not inductive\" differently from \"false\"."),
    ("<b>grind already produces counterexamples.</b>",
     "When <code>grind</code> fails, its report includes a <code>[cutsat] Assignment</code>, a model of the negated goal. Reading the "
     "parameter values out of it turns 5 of 7 failures into messages like <code>checked '+' may overflow. Possible counterexample: "
     "a = int.MaxValue, b = 1</code>. It's labelled \"possible\" because <code>grind</code> is incomplete and the model can be "
     "spurious. Running the Lean <code>#eval</code>, or the C# itself, on the values would confirm it. That's cheap, and it's the "
     "obvious next step for <b>Mapping Lean failures back to C# diagnostics and proof stubs</b>. <code>SafeDiv</code>'s "
     "<code>MinValue / -1</code> had no model, because <code>grind</code> gave up in bit-level reasoning."),
    ("The generated Lean is executable and matches .NET.",
     "The table below runs the same inputs through Lean's <code>#eval</code> on the generated defs and through the real .NET runtime. "
     "This is the basis for <b>Design of the differential-testing harness</b>."),
    ("Proof-friendliness drove three translation choices.",
     "(1) A tail-position <code>let t ← if …; pure t</code> defeated functional induction, so a peephole emits the <code>if</code> "
     "directly. (2) <code>simp_wf</code> rewrote the <code>toInt.toNat</code> termination measure into a form "
     "<code>grind</code> couldn't use, so it was dropped. (3) Without <code>grind ext</code>, record equality failed. The generated "
     "shape and the tactic have to be designed together, and that's what this prototype mainly shows."),
    ("Not covered yet.",
     "Loops (which belong to the loop-invariants ticket); <code>long</code>/<code>uint</code> faulting operations, since the prelude "
     "only models <code>int</code>; using a callee's proven postconditions instead of unfolding (recursive callees are currently "
     "opaque, so a caller can't prove anything about their result); and mutual recursion. "
     "<code>Contract.Decreases</code> only takes <code>int</code>."),
]
findings2_html = "".join(f"<li><p class='ft'>{t}</p><p>{b}</p></li>" for t, b in findings2)

lean_evals = (data / "eval-lean.txt").read_text().splitlines() if (data / "eval-lean.txt").exists() else []
net_evals = (data / "eval-dotnet.txt").read_text().splitlines() if (data / "eval-dotnet.txt").exists() else []
eval_rows = "".join(
    f"<tr><td><code>{esc(n.split(' ')[0])}</code></td><td><code>{esc(' '.join(n.split(' ')[1:]))}</code></td><td><code>{esc(l)}</code></td></tr>"
    for n, l in zip(net_evals, lean_evals))
eval_table = f"<table class='evals'><tr><th>call</th><th>.NET runtime</th><th>Lean <code>#eval</code> of the generated def</th></tr>{eval_rows}</table>"
prelude_src = (root / "src" / "LeanVerify.Tool" / "lean" / "Prelude.lean").read_text()
difftest = (data / "decimal-difftest.txt").read_text().splitlines() if (data / "decimal-difftest.txt").exists() else []
dt_rows = "".join(f"<tr><td><code>{esc(l.split(':')[0])}</code></td><td>{esc(l.split(':',1)[1].strip())}</td></tr>" for l in difftest if ":" in l and "rem cases" not in l)
dt_bug = next((l for l in difftest if "rem cases" in l), "")
dt_table = f"<table class='evals'><tr><th>operation</th><th>Lean model vs .NET 10 (bit-for-bit: sign, mantissa, scale, exception)</th></tr>{dt_rows}</table><p class='muted'>{esc(dt_bug)}</p>"
n_thms = (data / "decimal-theorems.txt").read_text().strip() if (data / "decimal-theorems.txt").exists() else "?"

findings3 = [
    ("A faithful <code>decimal</code> model, checked against the real runtime.",
     "<code>Dec</code> = sign, 96-bit mantissa, scale 0–28, so representation is kept (<code>1.0m</code> ≠ <code>1.00m</code> structurally). "
     "C# <code>==</code>/<code>&lt;</code> translate via <code>Dec.units</code>, an exact integer count of 10<sup>-28</sup>, because C# compares decimals by "
     "<i>value</i>. The rules for every operation come from a research pass over <code>Decimal.DecCalc.cs</code>: result scale, single "
     "half-even rounding, the sign of zero, <code>/</code> stripping trailing zeros, and a Roslyn quirk where <code>-0m</code> runs as +0. A "
     "differential harness then replays hundreds of thousands of random and edge-case operations through .NET and through the compiled Lean "
     "model. <b>Every operation agrees bit for bit</b>; see the table."),
    (f"{n_thms} proven lemmas, no <code>sorry</code>, standard axioms only.",
     "Rounding is within half a step, rounding is idempotent, and rounding to 2 places gives whole cents. ± is exact whenever the exact "
     "result has ≤ j decimals and fits, which is proven against .NET's real addition including its operand-ordering and zero rules. "
     "× is exact likewise, through all four .NET multiplication paths. ÷ by anything with |b| ≥ 1 never throws and |a/b| ≤ |a| + 1, proven "
     "through the scale search and zero-stripping. These are all theorems about the <i>same</i> definitions the differential test executes."),
    ("Making it automatic took one key change of encoding.",
     "<code>grind</code> handles huge <i>coefficients</i> fine but chokes on divisibility by huge <i>moduli</i>: \"10²⁶ ∣ x\" timed out even "
     "in trivial cases. So \"is whole cents\" is stated as an equation <code>units = 10²⁶ · cents</code>, with <code>cents</code> opaque, "
     "and the exactness lemmas are registered with <code>grind_pattern</code> on the terms the translator emits. Finance obligations went "
     "from 3 of 8 proven in 59 s to <b>16 of 16 in about 15 s</b>. The bill split is the heaviest at about 10 s, mostly case splitting."),
    ("<b>Counterexamples are now confirmed by execution.</b>",
     "<code>grind</code>'s model is only a candidate, and for decimals it is often spurious because <code>units</code> is opaque to it. So the "
     "tool now runs each candidate through the generated Lean, which is the faithful model, and reports it only if the fault or "
     "postcondition failure really happens: <code>amount = 0.005m</code> for the banker's-rounding bug, <code>orders = 0</code> for the "
     "empty-basket average. Unconfirmed candidates are silently dropped, so a shown counterexample is never wrong."),
    ("<b>Found a real .NET bug.</b>",
     "On x86-64, <code>a % b</code> sometimes throws <code>OverflowException</code> when the remainder is representable, e.g. "
     "<code>decimal.MaxValue % 1.0000000000000000000000000000m</code>. The research agent pinned an exact predicate for when it fires. On "
     "ARM64 the same code path probably returns a <i>wrong remainder silently</i>. The model currently computes the exact remainder, and "
     "the harness counts the x64 throws separately. <b>Decision needed</b>: model the x64 throw (\"never throws\" proofs then rule it out), "
     "or keep the exact model and document <code>%</code> as unverified on .NET."),
    ("Limits, honestly stated.",
     "Automation covers whole cents (2 dp), small results, and cents × cents (4 dp). Other precisions, such as rates with 4–6 dp feeding "
     "further arithmetic, and properties of variable × variable products, need more lemma families or companion proofs. "
     "<code>(int)decimal</code> and unbounded multiplication are caught but get no counterexample, because the model can't pin those values "
     "down. Proof time grows with case splitting. The x64 <code>%</code> question is open."),
]
findings3_html = "".join(f"<li><p class='ft'>{t}</p><p>{b}</p></li>" for t, b in findings3)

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
table.evals {{ border-collapse:collapse; font-size:13px }} table.evals td, table.evals th {{ border:1px solid var(--line); padding:4px 10px; text-align:left }}
details {{ margin-top:16px }} summary {{ cursor:pointer; color:var(--muted) }}
ol.findings li {{ margin-bottom:10px }} ol.findings p {{ margin:2px 0 }} .ft {{ font-weight:600 }}
</style></head><body><main>
<p class="muted">PROTOTYPE · wayfinder tickets <b>Walking skeleton: <code>Clamp</code> end to end</b> and <b>What the generated Lean looks like</b> · branch <code>prototype/walking-skeleton</code> · generated {datetime.date.today().isoformat()}</p>
<h1>LeanVerify walking skeleton</h1>
<p class="muted">Newest first: phase 3 (decimal, for finance), phase 2 (the shape of the generated Lean), phase 1 (plumbing, already accepted).</p>
<p>Phase 1 question: can one verified method go all the way from <code>[LeanVerify]</code> through Roslyn, generated <code>.lean</code> and <code>lake build</code>,
and come back as a C# diagnostic on the contract's location? What does the cheapest real pipeline look like, and which risks does it expose?</p>
<div class="card verdict"><b>Phase 1 verdict: yes.</b> The pipeline works under <code>dotnet build</code> in about a second of Lean time per project. Failed
contracts become clickable <code>error LV0001</code>s on the <code>[Ensures]</code> attribute, and unsupported code becomes <code>LV0002</code> at the
construct. The riskiest parts turned out to be the <b>user experience</b> (unreadable failures, contracts too weak to catch bugs), not the plumbing.</div>
<div class="pipeline"><span class="step">[LeanVerify] C#</span>→<span class="step">CoreCompile</span>→<span class="step">@(CscCommandLineArgs) → csc.rsp</span>→<span class="step">leanverify: rebuild Compilation</span>→<span class="step">IOperation → Lean defs + theorems</span>→<span class="step">lake build (obj/)</span>→<span class="step">source map</span>→<span class="step">file(l,c): error LVxxxx</span></div>
<h2>Phase 3: <code>decimal</code>, for finance</h2>
<p>Stu: <i>"decimal support is essential, because I see this being used in finance domains."</i> This phase adds a faithful
<code>System.Decimal</code> model, proven lemmas about it, automation that makes money properties prove without help, and counterexamples
confirmed by execution.</p>
<div class="card verdict"><b>Verdict:</b> yes, finance-style code verifies. The model is bit-for-bit faithful to .NET, with no
disagreements in the differential test. Realistic money properties prove automatically: rounding to cents, exact sums, VAT never
undercharging, a bill split whose parts always add up, no divide-by-zero. Realistic money bugs are caught with confirmed
counterexamples. Along the way the research found a real .NET <code>%</code> bug.</div>
<div class="tabs">{"".join(tabs[3])}</div>
{"".join(sections[3])}
<h3>The decimal model vs the real .NET runtime</h3>
{dt_table}
<h3>What phase 3 taught us</h3>
<ol class="findings">{findings3_html}</ol>

<h2>Phase 2: what the generated Lean looks like</h2>
<p>Wayfinder ticket <b>What the generated Lean looks like</b>. Instead of hand-writing Lean for representative methods, the
skeleton's translator was extended to generate it: the <code>Result</code> monad, fault sites, <code>checked</code>,
<code>/</code> and <code>%</code>, switch expressions, recursion with <code>Contract.Decreases</code>, records, and callee
preconditions.</p>
<div class="card verdict"><b>Verdict:</b> the shallow monadic shape (ADR 0001) works. Per-site fault obligations give
precise, actionable diagnostics. One generic tactic proved every true obligation. <code>grind</code>'s failure model gives
counterexamples almost for free.</div>
<div class="tabs">{"".join(tabs[2])}</div>
{"".join(sections[2])}
<h3>Executability: the same calls in .NET and in Lean</h3>
{eval_table}
<h3>What phase 2 taught us</h3>
<ol class="findings">{findings2_html}</ol>
<details><summary>The hand-written prelude (<code>Prelude.lean</code>, trusted)</summary>{code_block(prelude_src, lang="lean")}</details>

<h2>Phase 1: plumbing</h2>
<p class="muted">Each tab is a separate csproj built from clean with <code>dotnet build</code>. Red lines are where MSBuild placed the errors. These now run through the phase-2 translator.</p>
<div class="tabs">{"".join(tabs[1])}</div>
{"".join(sections[1])}
<h3>What phase 1 taught us</h3>
<ol class="findings">{findings_html}</ol>
<h2>Try it</h2>
<div class="card"><code>git checkout prototype/walking-skeleton &amp;&amp; prototype/walking-skeleton/run-demo.sh</code> rebuilds everything and regenerates this page.
To try a single project, run <code>dotnet build prototype/walking-skeleton/samples/Clamp.Failing</code>.</div>
</main>
<script>
document.querySelectorAll('.tab').forEach(b => b.onclick = () => {{
  document.querySelectorAll(`.tab[data-g=${{b.dataset.g}}], .panel.${{b.dataset.g}}`).forEach(e => e.classList.remove('active'));
  b.classList.add('active'); document.getElementById(b.dataset.t).classList.add('active');
}});
</script></body></html>"""
(root / "report" / "report.html").write_text(page)
print(f"wrote {root / 'report' / 'report.html'}")
