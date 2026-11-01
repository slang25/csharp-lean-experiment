# Design of the differential-testing harness

Type: grilling
Status: open
Blocked by: 07

## Question

How do we check that the translator is faithful by running each verified method in .NET and the generated Lean (`#eval` or a compiled Lean binary) on the same generated inputs and comparing results, including exceptions? Covers input generation, how values cross the language boundary, and when the harness runs (the tool's own test suite, user builds, or both).

## Comments

- 2026-10-31 (from **Prior art**): fuzzing found 55 bugs in Dafny's compilers, at least 9 of them soundness bugs, and comparing two implementations misses bugs where both share the same wrong assumption. Add generated programs with known answers, equivalent-program families and edge values. LeanCIL's per-method kernel-checked translation is a possible longer-term route.
- 2026-10-31 (from **What the generated Lean looks like**): `#eval` on the generated defs matches the .NET runtime on `SafeDiv(MinValue, -1)`, `SafeDiv(7, 0)`, `SignNoZero(0)` and `MidNaive(2e9, 2.1e9)`, including which exception. See `prototype/walking-skeleton/diffcheck/`. Faults carry site ids, so the harness can compare *where* an exception happened, not just whether one did.
