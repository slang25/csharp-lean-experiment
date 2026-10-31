# Translating loops and invariants into recursion and obligations

Type: grilling
Status: open
Blocked by: 07

## Question

How do `while`/`for`/`foreach` over local mutable state become total Lean recursive functions? Where do `Contract.Invariant` and `Contract.Decreases` sit, which obligations do they generate (initiation, preservation, termination), and how are `break`/`continue`/early `return` handled?

## Comments

- 2026-10-31 (from **Prior art**): Aeneas turns each loop into a body function plus a `loop` combinator, proven with `loop.spec(invariant, measure)`, and our `Invariant`/`Decreases` map onto it almost directly. Lean's experimental `vcgen` tactic is an alternative.
