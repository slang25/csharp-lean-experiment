# Type invariants for immutable value types

Type: grilling
Status: open
Blocked by: —

## Question

Real libraries keep values valid by construction. NodaTime caps an `Offset` at ±18 h and a `Duration` at ±16,777,215 days, checked in factories and constructors. Without invariants, every method taking such a type must cope with impossible field values. That caused about 18 of NodaTime's false positives. How are invariants stated and established? Options: (a) an `[Invariant(nameof(Pred))]` predicate on the type, proven at every constructor and assumed for every parameter and field; (b) invariants inferred from the guard clauses that dominate every construction path; (c) both, with (b) suggesting (a). Settle soundness for `default(T)` of structs, which bypasses constructors and may violate the invariant.

## Comments

- 2026-10-31: prototyped option (a) with a twist for unannotated code. Invariants are `[InvariantFor(typeof(T))]` static predicates in a **sidecar C# spec file** (`corpus/specs/NodaTime.Invariants.cs`), compiled into the same compilation. Each is assumed for parameters and `self`, and proven at every translated construction site (ghost `checkInv`, obligation LV0008). Untranslated construction sites are a trust boundary.
  - **Result:** with 3 one-line invariants, NodaTime's invariant-caused false positives disappear. Inference (option b) and the `default(T)` soundness question remain open.
