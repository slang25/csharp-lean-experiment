# What the generated Lean looks like

Type: prototype
Status: claimed
Blocked by: 02, 05

## Question

Hand-write the Lean we would generate for 4–5 representative C# methods (arithmetic with overflow, a `switch` expression with patterns, recursion, a record, a loop), using the shallow monadic embedding. Settle the `Result` monad's shape, how integer types map, how `checked`/`unchecked` appear, and how contracts and implicit absence-of-runtime-errors obligations are stated as theorems. Do the obligations actually discharge automatically?

## Comments

- 2026-10-31 (from **Prior art**): copy Aeneas: an opaque `Result` with lemmas, an error enum plus a separate divergence case, unchecked arithmetic as pure wrapping operations, and a spec for each callee so proofs can step through calls.
- 2026-10-31: AFK build done, waiting for Stu's assessment before resolution. Built as phase 2 of the walking skeleton, which generates the Lean rather than hand-writing it (branch `prototype/walking-skeleton`). [Report](https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-1639-leanverify-skeleton-phase2.html).
  - **Draft verdict:** `def M : Result T := do …` in A-normal form. Each throw site gets a numbered `Fault` and its own obligation (`M args ≠ .error ⟨kind, site⟩`). `Requires` becomes `M.requires`, checked as a ghost `callWithPre` at call sites. Records become `@[ext, grind ext]` structures.
  - **Proofs:** one tactic (`lv_auto`, plus `fun_induction` for recursion) proved all 16 true obligations. Recursive postconditions must be inductive.
