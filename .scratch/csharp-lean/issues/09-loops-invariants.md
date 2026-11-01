# Translating loops and invariants into recursion and obligations

Type: grilling
Status: open
Blocked by: 07

## Question

How do `while`/`for`/`foreach` over local mutable state become total Lean recursive functions? Where do `Contract.Invariant` and `Contract.Decreases` sit, which obligations do they generate (initiation, preservation, termination), and how are `break`/`continue`/early `return` handled?

## Comments

- 2026-10-31 (from **Prior art**): Aeneas turns each loop into a body function plus a `loop` combinator, proven with `loop.spec(invariant, measure)`, and our `Invariant`/`Decreases` map onto it almost directly. Lean's experimental `vcgen` tactic is an alternative.
- 2026-10-31 (from **What the generated Lean looks like**): recursion already behaves like loops do. `SumTo` with `result ≥ 0` is true but can't be proven by `fun_induction` (not inductive), while `0 ≤ result ≤ n*1000` proves instantly. Termination via `Decreases` works, using the ghost-checked callee precondition that is in scope at the recursive call.
