# What the generated Lean looks like

Type: prototype
Status: open
Blocked by: 02, 05

## Question

Hand-write the Lean we would generate for 4–5 representative C# methods (arithmetic with overflow, a `switch` expression with patterns, recursion, a record, a loop), using the shallow monadic embedding. Settle the `Result` monad's shape, how integer types map, how `checked`/`unchecked` appear, and how contracts and implicit absence-of-runtime-errors obligations are stated as theorems. Do the obligations actually discharge automatically?

## Comments

- 2026-10-31 (from **Prior art**): copy Aeneas: an opaque `Result` with lemmas, an error enum plus a separate divergence case, unchecked arithmetic as pure wrapping operations, and a spec for each callee so proofs can step through calls.
