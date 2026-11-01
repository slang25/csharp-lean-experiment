# LeanVerify on FixedMath.Net: experience log

Running log from trying the tool on an untried project, in the order things happened. Upstream is
`asik/FixedMath.Net` at `b2adac7` (2018-04-10). Tool is at `65ca518` plus the fixes below. Severity is
how much this would hurt a real user: **blocker**, **high**, **medium** or **low**.

## Choosing a project

Scanned 11 candidates. Most scans took a few seconds each.

- **High:** coverage is what picks the project. 10 of the 11 fell between 0% and 4.5%, usually because a
  struct has one non-`readonly` field, which puts its whole type outside the subset. Most game-oriented
  fixed-point libraries are written this way.
- **Low:** `monetary`, scanned from the repo root, reports 156 compile errors and the output says only
  "missing deps are expected". A user can't tell which methods that distorts.

## Getting it to run

| # | Severity | What happened |
|---|---|---|
| 1 | high | No `--help`, usage message or argument validation. Every mistake prints a `KeyNotFoundException` stack trace, usually about `--out`. |
| 2 | high | `--refs` has no default. It needs a path like `~/.local/share/dotnetup/dotnet/packs/Microsoft.NETCore.App.Ref/10.0.14/ref/net10.0`, which I got by reading an old job's command file. A bad path prints a `DirectoryNotFoundException` stack trace. |
| 3 | **high** | `--strict` with no value is **silently ignored** when it comes last, because arguments are parsed in pairs. The run looks normal and just reports fewer problems (2 obligations rather than 31). |
| 4 | medium | `--filter NoSuchMethod` exits 0 with "0 verified method(s), 0/0 obligation(s) proven". A typo in CI reads as a pass. |

## Running it

| # | Severity | What happened |
|---|---|---|
| 5 | **blocker (fixed)** | Scan and hunt ignored `operator`, conversion and constructor declarations. FixedMath.Net's API is mostly operators, so the first scan reported 34 methods and missed `+`, `-`, `%`, unary `-`, every comparison and every cast. Nothing warns that they're missing. |
| 6 | **blocker (fixed)** | All conversion operators of a type share the metadata name `op_Explicit`, so they collided on one Lean name. |
| 7 | blocker (fixed) | `decimal → long` had no model, so the only public conversion that can really throw couldn't be checked. |
| 8 | high | The summary says "27 verified method(s)". Plain mode generates obligations for only 4 of them, and 1 obligation is proven. It's "27 methods translated", and the wording overstates it. |
| 9 | high | Only 1 of 27 alarms comes with a counterexample. The extractor and boundary search handle only `int` and `decimal` parameters, so `Fix64` (a `long` in a struct) gets "`grind` failed", even for `y = 0` on `%`. Every other alarm is triaged by hand. |
| 10 | high | Strict mode is noise on bit-level code. It flags `(long)((ulong)x & mask)` and wrap-then-detect saturation, both deliberate. 27 alarms, 0 bugs. |
| 11 | high | Timeouts look like findings. 12 of the 27 strict alarms are `FastMul` heartbeat timeouts, reported with the same LV0006 as everything else. At least 10 of those 12 can't happen. |
| 12 | high | Raising the budget doesn't help. `--filter FastMul --heartbeats 1000000` ran for 17 minutes, hit the 8 GB cap, was OOM-killed and printed nothing, because lake's output is only read after it exits. I estimate one method's timeouts take ~200 s of the 219 s strict run. |
| 13 | medium | Prose documentation doesn't count. `FastMod`'s summary says "throws if x == MinValue and y == -1" and `FastAbs` says "`FastAbs(Fix64.MinValue)` is undefined", but only `<exception cref>` suppresses an alarm. |
| 14 | medium | Tests that pin behaviour don't count either. `Fix64Tests.LongToFix64AndBack` pins the `(Fix64)long` wrap, but nothing can say "intended". There's no suppression or baseline mechanism. |
| 15 | medium | Lean names aren't stable: `FastMod` is `safe_s2_*` in one mode and `safe_s22_*` in the other, so a baseline couldn't key on them. |
| 16 | medium | Hunt doesn't list what it proved. To see which obligation was the "1/8" I had to join `sourcemap.json` against the log. |
| 17 | medium | There are no lemmas for `Dec.ofInt64`, only `ofInt32`. `(decimal)Fix64` therefore gets two false alarms for dividing by the literal 2^32. A 10-line hand proof closes both (`lean/Dec64.lean`). |
| 18 | low | Misleading text: a silent wrap is reported as "Could not prove this never throws". `m_rawValue.GetHashCode()` gets "'Int64' has mutable state". |
| 19 | low | Hunt never mentions compile errors, so with missing dependencies methods can silently drop out. It didn't matter here (0 errors) but would on `Bytex.Core` (48 errors). |
| 20 | positive | Scan is fast (~5 s, including 50k lines of lookup tables). Plain hunt took under 10 s of tool time, and strict was around 2 GB when I sampled it. No install trouble: Lean and lake just worked. |
| 21 | positive | No spec or annotation was needed: every raw `long` is a valid `Fix64`, so `--spec` didn't come into it. |
| 22 | positive | The 4 strict proofs are real, and the unguarded twins act as controls: `Abs` is proven and `FastAbs` alarms; `%` is proven safe on `MinValue % -1` and `FastMod` alarms. The tool sees the guard. |

## Tool fixes made

All three were blocking and all are small.

1. `Scan.cs`: scan and hunt now take `BaseMethodDeclarationSyntax`, which adds operators, conversions and constructors (friction 5).
2. `Translator.cs`: conversion operators get a Lean name that includes their types (friction 6).
3. `DecimalTranslation.cs`, `Prelude.lean`: added `D.toInt64`, the `decimal → long` conversion (friction 7).

Checked afterwards: the samples give the same counts as a clean build of `HEAD`
(Finance.Caught 3/8, Phase2.Caught 2/8). NodaMoney strict still gives its one alarm, the real
`FastMoney.Negate` bug.

**Side effect on earlier results:** fix 1 changes the scan numbers already recorded. NodaMoney goes from
12/244 to 30/370 and NodaTime from 90/1346 to 204/1716. The earlier hunts never used operators as entry
points. NodaMoney has been re-run. **NodaTime has not, so "0 unexplained alarms" only covers the old
entry points.**
