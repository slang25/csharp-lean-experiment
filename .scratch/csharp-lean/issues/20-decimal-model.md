# Faithful `decimal` in Lean, with proof automation

Type: prototype
Status: claimed
Blocked by: 07, 19

## Question

How is `decimal` modelled in Lean so that it is faithful to .NET (checked by differential testing) and still lets finance properties prove automatically? Decide: the representation; how value equality is distinguished from representation (`1.0m == 1.00m`); which lemmas automation needs (exact add/sub/mul, rounding bounds, scale after `Math.Round`); what is realistically provable about division; and how decimals inside records compare.

## Comments

- 2026-10-31: AFK build done, waiting for Stu's assessment before resolution. Built as phase 3 of the walking skeleton (branch `prototype/walking-skeleton`; Lean in `src/LeanVerify.Tool/lean/LeanVerify/`, harness in `decimal/`). [Report](https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-1832-leanverify-skeleton-phase3-decimal.html).
  - **Draft verdict: finance code verifies.**
    - The `Dec` model is bit-for-bit faithful: 2.3M differential cases across 18 operations, zero disagreements.
    - 75+ lemmas are proven, with no `sorry` and only the standard axioms.
    - Values are reasoned about via `Dec.units` (exact Int). "Whole cents" is an equation `units = 10^26 · cents`, because `grind` can't handle divisibility by huge moduli.
    - Finance samples prove 16 of 16, and 6 of 6 realistic bugs are caught.
    - Counterexamples are now confirmed by executing the model.
  - **Open:** see **How to treat the .NET x86-64 decimal `%` bug**. Automation covers 2 dp, small results and cents × cents; other precisions need more lemma families.
