#!/usr/bin/env python3
"""PROTOTYPE: bake-off matrix (data from the runs on 2026-10-31; see ticket 24)."""
import html, pathlib
rows = [
  # method, bug kind, unit tests, PBT @100 (default), PBT @10k x3 runs, Stryker (body), LeanVerify
  ("LineTotalPence", "int overflow inside the documented caps (region)", "found", "found (both libs)", "found 3/3", "suite kills mutants", "found · 46341 × 46341"),
  ("MidPricePence", "(bid+ask)/2 overflow (region, large prices)", "found", "found (both libs)", "found 3/3", "suite kills mutants", "found · bid = ask = 2³⁰"),
  ("SafeRatio", "int.MinValue / -1 throws (needle)", "found (boundary test)", "missed", "CsCheck 2/3, FsCheck 0/3", "suite kills mutants", "found · MinValue / -1"),
  ("ToPenniesCommercial", "banker's rounding instead of half-up (midpoints)", "found (doc example 2.345)", "found", "found 3/3", "suite kills mutants", "found · 0.005m"),
  ("DeliveryCharge", "> 150 instead of ≥ 150 (exact-value needle)", "found (boundary test)", "missed", "1/3 each lib", "survivor = the bug (>=)", "found · £150"),
  ("AverageOrderValue", "orders = 0 divides by zero (control)", "found", "found ~5/6 runs (FsCheck), rarely (CsCheck)", "found 3/3", "suite kills mutants", "found · orders = 0"),
  ("UnitPrice", "unit × qty never reconciles for 1/3 etc. (control)", "found", "found", "found 3/3", "—", "found · £1 / 999"),
  ("SplitThreeWays", "leftover pennies go on the wrong share (doc only, not in Ensures)", "found", "found", "found 3/3", "—", "<b>missed</b>: proved the (weaker) Ensures"),
  ("SpreadPence", "correct", "pass", "pass", "pass", "", "<b>proved</b>"),
  ("AddVat", "correct", "pass", "pass", "pass", "", "<b>proved</b>"),
  ("Refund", "correct", "pass", "pass", "pass", "", "<b>proved</b>"),
]
th = "".join(f"<th>{h}</th>" for h in ["method","bug","unit tests (141)","property tests, default 100 iterations","property tests at 10,000 iterations (3 runs)","Stryker","LeanVerify"])
def cell(s):
    cls = "miss" if s.startswith("missed") or "<b>missed" in s else ("hit" if s.startswith("found") else "")
    return f"<td class='{cls}'>{s}</td>"
trs = "".join("<tr>" + f"<td><code>{m}</code></td><td>{html.escape(b)}</td>" + "".join(cell(x) for x in r) + "</tr>" for (m,b,*r) in rows)
page = f"""<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>LeanVerify bake-off</title><style>
:root{{--bg:#fbfaf8;--fg:#1d1d1f;--muted:#6b6b70;--line:#e6e3de;--hit:#1f7a4d;--miss:#b3261e;--card:#fff}}
@media (prefers-color-scheme:dark){{:root{{--bg:#16161a;--fg:#e8e6e3;--muted:#9a9aa2;--line:#2c2c33;--hit:#5cc08a;--miss:#ff8a80;--card:#1d1d22}}}}
body{{margin:0;font:15px/1.55 system-ui,sans-serif;background:var(--bg);color:var(--fg)}} main{{max-width:1300px;margin:0 auto;padding:28px 20px}}
table{{border-collapse:collapse;font-size:13.5px;width:100%}} td,th{{border:1px solid var(--line);padding:6px 8px;text-align:left;vertical-align:top}}
th{{background:var(--card)}} td.hit{{color:var(--hit)}} td.miss{{color:var(--miss);font-weight:600}} .muted{{color:var(--muted)}}
.card{{background:var(--card);border:1px solid var(--line);border-left:4px solid var(--miss);border-radius:8px;padding:14px 18px;margin:14px 0}}
code{{font:12.5px ui-monospace,monospace}} li{{margin-bottom:8px}}</style></head><body><main>
<p class="muted">PROTOTYPE · wayfinder ticket <b>Bake-off: does LeanVerify find bugs that unit, property and mutation testing miss?</b> · 2026-10-31</p>
<h1>Bake-off: LeanVerify vs a strong test suite</h1>
<p>A pricing module with 11 methods: 3 correct, 8 with a realistic bug. A separate agent, not told about the bugs, wrote the suite it
would ship: 198 tests (141 unit, 28 FsCheck, 29 CsCheck) using the same doc comments and contracts as its spec. Stryker measured that
suite. LeanVerify ran on the same code.</p>
<div class="card"><b>Honest verdict: this round does not meet the bar.</b> A careful tester who thinks in boundaries found <i>every</i>
bug with unit tests, including the needles (<code>int.MinValue / -1</code>, exactly £150). The tester also caught a bug LeanVerify missed,
because the spec it was given (the <code>Ensures</code>) didn't state the rule the doc comment did.</div>
<table><tr>{th}</tr>{trs}</table>
<h2>What it does show</h2>
<ul>
<li><b>Needles are probabilistic for property tests and deterministic for proof.</b> With the iteration counts people actually use (100),
FsCheck and CsCheck missed <code>SafeRatio</code> and <code>DeliveryCharge</code>. At 100× iterations they find them only in some runs. A
failed proof is the same every build, and comes with a counterexample confirmed by execution.</li>
<li><b>Only LeanVerify gives a guarantee for the correct methods.</b> The suite passing means "no failure in 198 tests plus a few
thousand random inputs". The proofs mean "no failure for any input in the contract's domain".</li>
<li><b>Mutation testing measured the suite, not the bugs.</b> 19/20 body mutants were killed. The one survivor <i>is</i> the fix
(<code>&gt;</code> → <code>&gt;=</code>). That's the gap: Stryker asks whether tests notice changes, not whether the code meets the
spec.</li>
<li><b>Proof is only as good as the spec.</b> <code>SplitThreeWays</code> satisfies its <code>Ensures</code> (shares add up, whole
pennies) but breaks its doc ("leftover pennies go on the third share"). This is the weak-contract risk again, now with a real example.
The tester also caught that I'd written one <code>Ensures</code> with its inequalities reversed.</li>
<li><b>The bug set was too easy.</b> Every bug sat at a boundary a careful engineer enumerates: type extremes, documented thresholds,
the doc's own example. To separate the tools, round 2 needs bugs whose triggers aren't on an obvious boundary and are rare under random
generation: interactions of two conditions, equalities between inputs, the 96-bit/28-digit limits of decimal. Better still, it should use
real code from the target corpus, where nobody chose the bugs.</li>
</ul>
<p class="muted">Data: tester's suite is on branch <code>bakeoff/tests</code>; Stryker report at
<a href="https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-1925-bakeoff-pricing-stryker.html">the tester's Stryker HTML</a>;
the 10k-iteration runs used <code>[Property(MaxTest = 10000)]</code> and <code>CsCheck_Iter=10000</code>.</p>
</main></body></html>"""
pathlib.Path("bakeoff-report.html").write_text(page)
