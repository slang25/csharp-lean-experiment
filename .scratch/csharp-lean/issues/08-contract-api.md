# How the C# contract API reads

Type: prototype
Status: open
Blocked by: —

## Question

What exactly does the C# contract surface look like? Covers `Contract.Requires`/`Invariant`/`Decreases` calls in the body and `[Ensures(nameof(Pred))]` predicate methods, plus how postconditions refer to the result and to parameters' old values, how contracts are erased at runtime, and the namespaces and package they live in. Write it against a handful of sample methods and react to how it reads.

## Comments

- 2026-10-31 (from **Prior art**): don't reuse `System.Diagnostics.Contracts`. Its `Invariant` means an object invariant, its calls are compiled out without `CONTRACTS_FULL`, and it has no `Decreases`. Ship our own contract class. Also decide whether contract predicates are evaluated with mathematical integers (SPARK and Verus do this by default) or with C#'s wrapping arithmetic.
