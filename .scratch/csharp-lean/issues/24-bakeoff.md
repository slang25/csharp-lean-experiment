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
