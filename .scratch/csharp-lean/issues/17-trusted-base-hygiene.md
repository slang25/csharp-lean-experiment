# Trusted base and proof hygiene

Type: grilling
Status: open
Blocked by: 07

## Question

What does a "verified" result actually promise, and which checks enforce that? Decide:
- which tactics automatic discharge may use (`bv_decide` and `native_decide` add an axiom that trusts compiled code);
- an axiom audit (no `sorry` or stray axioms);
- a coverage check (every verified method has a checked theorem);
- vacuity detection (contradictory preconditions, SPARK's "smoke detector");
- a published list of what we trust: translator, prelude models, Lean kernel, compiler.
