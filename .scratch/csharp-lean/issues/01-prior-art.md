# Prior art: Aeneas, Hax, Verus, Dafny, SPARK and any .NET→prover efforts

Type: research
Status: resolved
Blocked by: —

## Question

How do the closest existing tools translate an imperative or functional source language into a proof assistant or verifier, and what should we copy or avoid? Cover Aeneas (Rust→Lean), Hax (Rust→F*/Lean/Coq), Verus, Dafny (including its C# backend), SPARK/GNATprove, Code Contracts/Spec#, and any existing C#/.NET→Lean/Coq/F* project. For each, cover: embedding style (shallow or deep, monadic or pure), how loops and invariants are handled, how runtime errors and overflow become obligations, how contracts are written, how proof failures are reported to the user, and how they trust the translator.

## Context

Findings: branch `research/prior-art`, file `research/prior-art.md` (research agent started 2026-10-31).

## Answer

Resolved 2026-10-31. Full report: branch `research/prior-art` (commit `6565e8a`), file `research/prior-art.md`.

- **Embedding:** Aeneas is the template, with a shallow monadic `Result`, an error enum and a separate divergence case, and it is executable. Keep `Result` opaque and reason through lemmas, as Aeneas has done since September 2026. This confirms ADR 0001.
- **Loops:** Aeneas turns each loop into a body function plus a `loop` combinator, proven with `loop.spec(invariant, measure)`. Our `Invariant`/`Decreases` map onto it almost directly. Lean's `vcgen` tactic is an experimental alternative.
- **Overflow:** C# is not Rust. Unchecked overflow wraps and is defined behaviour, so it translates to pure wrapping operations. Only `checked` code, `/`, `%` and `MinValue/-1` can fail. Verus and Code Contracts offer an optional "unintended overflow" check.
- **Contract arithmetic:** SPARK and Verus use mathematical integers in spec expressions by default. Our C# contract predicates would wrap if translated literally.
- **Contract API:** don't reuse `System.Diagnostics.Contracts`. Its `Invariant` means an object invariant, its calls are compiled out unless `CONTRACTS_FULL` is set, and it has no `Decreases`. Ship our own library plus an analyzer, which Spec# experience also supports.
- **Generated code vs proofs:** regenerate the translated code on every run, keep proofs in files the tool never touches, and keep names stable (hax, Aeneas). The automation pattern is to step through using each callee's spec, then finish with `grind`/`omega`.
- **Error reporting:** report errors as a check kind plus a C# span (Verus, Dafny, SPARK), not raw Lean output. hax's raw Lean output is a cautionary example.
- **Translator trust:** differential testing alone is not enough. Fuzzing found 55 bugs in Dafny's compilers, at least 9 of them soundness bugs. Add generated programs with known answers, equivalent-program families and edge values.
- **Proof hygiene:** run an axiom audit (no `sorry`), check that every method has a checked theorem, check that preconditions aren't contradictory (SPARK's "smoke detector"), and publish what we trust.
- **No source-level C#→prover translator exists.** LeanCIL (Nethermind, about two weeks old) models compiled IL in Lean and kernel-checks each translation. It's a possible future route for trusting the translator; its cost is that proofs are about stack-machine states.
