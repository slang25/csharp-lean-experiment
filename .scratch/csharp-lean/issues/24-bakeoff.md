# Bake-off: does LeanVerify find bugs that unit, property and mutation testing miss?

Type: prototype
Status: claimed
Blocked by: —

## Question

Stu's bar for usefulness (2026-10-31): "catch something that typical unit tests, property tests, or mutation tests otherwise wouldn't find". Being proved strictly correct also counts. Take a realistic pricing/billing module (`prototype/walking-skeleton/bakeoff/Pricing/`) containing correct methods and realistic bugs of different kinds: region bugs, needle bugs, and controls tests should catch easily. An independent agent, not told about the bugs, writes the test suite it would ship: unit tests plus FsCheck and CsCheck property tests. Measure that suite with Stryker and with property tests at heavier iteration counts. Compare with LeanVerify on detection, counterexamples, and proofs of the correct methods.
