# Bake-off: does LeanVerify find bugs that unit, property and mutation testing miss?

Type: prototype
Status: claimed
Blocked by: —

## Question

Stu's bar for usefulness (2026-10-31): "catch something that typical unit tests, property tests, or mutation tests otherwise wouldn't find". Being proved strictly correct also counts. Take a realistic pricing/billing module (`prototype/walking-skeleton/bakeoff/Pricing/`) containing correct methods and realistic bugs of different kinds: region bugs, needle bugs, and controls tests should catch easily. An independent agent, not told about the bugs, writes the test suite it would ship: unit tests plus FsCheck and CsCheck property tests. Measure that suite with Stryker and with property tests at heavier iteration counts. Compare with LeanVerify on detection, counterexamples, and proofs of the correct methods.

## Comments

- 2026-10-31, round 1. [Report](https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-1927-leanverify-bakeoff-round1.html). The tester's suite is on branch `bakeoff/tests` and copied to `bakeoff/Pricing.Tests/`.
  - **Result:** the bar is not met. The independent tester's unit tests found all 8 bugs, including the needles `int.MinValue / -1` and exactly £150.
  - **Property tests:** at 100 iterations they missed both needles; at 10,000 iterations they found them only in some runs.
  - **Mutation testing:** Stryker killed 19 of 20 body mutants, and the survivor is the fix itself.
  - **LeanVerify:** flagged 7 of 8, all with confirmed counterexamples, and proved the 3 correct methods.
  - **LeanVerify's miss:** `SplitThreeWays` breaks its doc comment but not its weaker `Ensures`.
  - **Lesson:** the bugs sat on boundaries a careful engineer enumerates. Round 2 needs non-boundary triggers (interactions, equalities, decimal 96-bit/28-digit limits) or real corpus code (see **Target corpus: what real C# must v1 verify to be useful?**).
- 2026-10-31, round 2 (real code, see the report linked from **Target corpus: what real C# must v1 verify to be useful?**).
  - **Result:** no real bugs. NodaTime's 89 zero-annotation obligations break down as follows:
    - 14 proven;
    - 15 documented exceptions;
    - about 60 false positives from missing type invariants (now **Type invariants for immutable value types**), caller context (now **Caller context for zero-annotation checking**) and decimal lemmas.
  - **Confirmation:** every candidate was checked against the real library. One counterexample is genuine at the method level but unreachable.
  - **Methodology lesson:** compiler options (checked arithmetic) must come from the real build. 79 bogus alarms appeared before that was fixed.
- 2026-10-31, round 3 (NodaMoney). [Report](https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-2159-leanverify-nodamoney-bug.html).
  - **Finding: a real bug.** `FastMoney.Negate` returns the same negative amount for `long.MinValue` ticks, a value NodaMoney's own tests construct. The unchecked negation wraps, whereas the rest of the type uses `checked`.
  - **How it was found:** LeanVerify found it with zero annotations, as the only alarm over the in-subset public API, and it was confirmed on the real library.
  - **Who else would have:**
    - NodaMoney's own suite: missed (no `FastMoney` negation test).
    - A typical unit test: passes and kills the mutant.
    - FsCheck, and property tests over amounts: missed.
    - CsCheck over raw ticks: finds it, because its `Gen.Long` is edge-biased (0.7% `long.MinValue`).
  - **Upstream:** not reported. That's an outward-facing action needing Stu's go-ahead.
- 2026-11-01, round 4 (FixedMath.Net). [Report](https://stu-devbox.mongoose-escalator.ts.net/share/2026-11-01-1049-leanverify-fixedmath.html). Test harness and log in `prototype/walking-skeleton/corpus/fixedmath/`.
  - **Result: no bugs.** Strict hunt gave 27 alarms: 4 implicit preconditions, 11 documented or intended behaviours, 12 tool limitations. Every one was checked on the real code (23 of 23 triage tests pass).
  - **Why this project:** best coverage of 11 candidates (`Fix64`, one `long`-backed struct, 28 of 56 methods in the subset). The other 10 were 0–4.5%, usually from a single non-`readonly` field.
  - **Proofs:** 4 of 31 strict obligations. The guarded `Abs` and `%` are proven where their unguarded twins `FastAbs` and `FastMod` alarm, so the tool does see the guards.
  - **Calibration, not a LeanVerify result:** an exact `BigInteger` oracle over 1.4M edge-biased pairs of `+ - * / %` found no mismatches, and the unreachable methods threw nothing undocumented. So this looks like a correct library, not a missed bug.
  - **Who else would have:** nothing to find. The project's own tests already pin some of the behaviour behind these alarms, such as the `(Fix64)long` wrap and `Ceiling(MaxValue)`.
  - **Limits:**
    - The 17 hardest public methods are unreachable (`*`, `/`, `Sqrt`, trig): loops and `ref`/`out`.
    - Hunt can't tell whether a result is right, only whether it throws or wraps.
    - 1 alarm in 27 had a counterexample.
    - `FastMul` timed out at 200k heartbeats and was OOM-killed at 8 GB at 1M, with no output.
  - **Tool fixes:** scan and hunt now include operators, conversions and constructors; conversion operators get distinct Lean names; `decimal → long` is modelled.
  - **Earlier results affected:** the first fix moves scan numbers (NodaMoney 12/244 → 30/370, NodaTime 90/1346 → 204/1716), and earlier hunts never used operators as entry points. NodaMoney strict was re-run and still gives its one alarm. **NodaTime hasn't been re-run, so its "0 unexplained alarms" only covers the old entry points.**
  - **Upstream:** nothing reported.
- 2026-11-01, NodaTime re-run with operators and constructors as entry points, after the PR #1 review fixes: 110 methods, 31 obligations, 8 proven, 23 documented, no unexplained alarms, so the earlier result holds. The run also hit one tool bug (LV0003, `f_«end»` isn't a Lean identifier), now fixed. Only `Interval` was re-hunted after that fix (5 methods, clean).
- 2026-11-01, round 5 (NodaTime, full re-run with operators and constructors). [Report](https://stu-devbox.mongoose-escalator.ts.net/share/2026-11-01-1411-leanverify-nodatime-operators.html). Results and tests in `prototype/walking-skeleton/corpus/nodatime/`.
  - **Result: no bugs, and "0 unexplained alarms" still holds**, but it says little about operators.
    - Plain: 110 entry points, 31 obligations, 8 proven, 23 documented, 0 alarms.
    - Strict, first run with the spec: 34 obligations, 10 proven, 23 documented, 1 alarm.
    - Strict with a new `LocalTime` invariant: 11 proven, 23 documented, 0 alarms.
  - **The new entry points added nothing to check.** The 55 in reach (49 operators, 6 constructors) have no fault sites, so no obligations. 72 of the 121 public operators stay out of the subset, including all binary arithmetic on `Duration`, `Instant`, `Offset`, `Duration64` and `Instant64`. NodaTime declares no conversion operators.
  - **Causes:** today's plain run matches the recorded run on all 31 obligations and outcomes, so neither the new entry points nor the soundness-review batch changed it. The batch's commits are squashed, so this compares outcomes and doesn't test each fix.
  - **Triage:** the strict alarm, `Period.NanosecondsBetween`, is a false alarm from a missing invariant, on an old entry point. `Period.cs:908` is a second false alarm, hidden under the documented label: a timeout on a cast that can't overflow. The other 22 documented sites are reachable (49 of 49 triage tests pass, compiled with checked arithmetic on).
  - **Limits:**
    - All four invariants are assumed: no translated code constructs those types, so there are no LV0008 obligations.
    - 15 of the 23 documented lines are heartbeat timeouts.
    - Hunt can't tell whether a result is right.
  - **Tool:** no changes. Friction is in `corpus/nodatime/experience-log.md`.
  - **Upstream:** nothing reported.
  - **Record correction:** round 4 says NodaTime hadn't been re-run, but the entry after it records a plain re-run at 110 methods. This round adds a clean full plain run after the LV0003 fix, and the first strict run with the spec.
