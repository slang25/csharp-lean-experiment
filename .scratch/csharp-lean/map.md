# Map: C# → Lean verification (`[LeanVerify]`)

Label: wayfinder:map

## Destination

A **v1 spec** for an open-source NuGet tool. It verifies `[LeanVerify]` C# methods by translating a pure subset into Lean 4 and proving their contracts. Alongside it, a **walking skeleton** that takes one verified method end to end (Roslyn → generated `.lean` → `lake build` → result reported as a C# diagnostic) to derisk the spec. The full build happens after the map.

## Notes

- Domain: program verification, Roslyn, Lean 4. Vocabulary is in [GLOSSARY.md](../../GLOSSARY.md): use its terms.
- Skills: consult `domain-modeling` (keep GLOSSARY.md and `docs/adr/` current) on every ticket. Grilling tickets also use `grilling`.
- **Override of plan-only mode:** prototype tickets may produce real, working code (the walking skeleton and hand-written Lean samples). The full implementation still stays off the map.
- Tracker: local markdown (this directory). Tickets are in `issues/`. Research findings go on throwaway `research/<slug>` branches.
- Toolchain on this box: .NET 10 / 11-rc via dotnetup (read `~/.claude/docs/dotnetup.md`). Lean v4.35.0 is installed via elan in `~/.elan`; non-login shells need `export PATH=$HOME/.elan/bin:$PATH`.
- Settled while charting (2026-10-31). These are the destination's premises:
  - Contracts are written in C#. Automatic discharge is tried first, and companion proofs cover the rest.
  - Faithful semantics by default, with opt-in idealisation that turns its assumptions into proof obligations.
  - Shallow monadic embedding: methods become Lean `def`s returning a `Result` ([ADR 0001](../../docs/adr/0001-shallow-monadic-embedding.md), [ADR 0002](../../docs/adr/0002-faithful-semantics-by-default.md)).
  - Absence of runtime errors is an implicit proof obligation on every verified method.
  - **`decimal` is in v1** (Stu, 2026-10-31): finance is a target domain, so faithful `decimal` support is essential.
  - v1 pure subset: ints, bool, control flow, pattern matching, recursion, loops, records, readonly structs, read-only arrays/spans, generics (including `INumber<T>`), `string`, LINQ, enums and nullable value types.
  - Contracts: `Contract.Requires`/`Invariant`/`Decreases` calls in the body, and `[Ensures(nameof(Pred))]` predicate methods.
  - Total by default: termination is an obligation, and there is no `partial`.
  - Calls between verified methods unfold the callee. Unverified calls are forbidden apart from a small trusted prelude.
  - Generated Lean depends only on Lean core and Std. Companion proofs may opt into Mathlib.
  - A Roslyn analyzer gives live diagnostics without running Lean. An MSBuild task or `dotnet leanverify` emits Lean, runs `lake` and maps failures back to C#.
  - On failure: a C# diagnostic with the unsolved goal, plus a companion-proof stub.
  - The translator is trusted through differential testing (.NET vs Lean `#eval`).
  - Generated Lean goes in `obj/`. Companion proofs live in a checked-in Lake project next to the `.csproj`. Obligation names are stable.

## Decisions so far

<!-- one line per closed ticket -->

- [Lean 4 fixed-width integers and how well the automation handles them](issues/02-lean-integers-automation.md): use core `IntN`/`UIntN`, which match C# unchecked arithmetic except division by zero, `MinValue/-1` and small-int promotion; build `checked` from the `BitVec` overflow predicates; `grind` handles linear goals; pin Lean v4.35.0
- [What Roslyn analyzers, MSBuild tasks and NuGet packaging allow, including bootstrapping Lean](issues/04-roslyn-msbuild-nuget.md): the analyzer only reports diagnostics; the translator works on `IOperation` and runs in a separate `leanverify` process launched by a `ToolTask`, which rebuilds the Compilation from `CscCommandLineArgs`; errors go out in canonical MSBuild format; two NuGet packages; elan fetches the pinned Lean, which isn't bundled
- [Modelling .NET strings and collections faithfully in Lean](issues/03-strings-collections.md): `string` = bounded `Array UInt16` (not Lean `String`), `char` = `UInt16`; arrays/spans are bounded `Array` structures with `ImmutableArray` as `Option`; `T?` = `Option` with hand-written lifted operators; enums wrap their underlying integer; reference `==` is rejected
- [Prior art: Aeneas, Hax, Verus, Dafny, SPARK and any .NET→prover efforts](issues/01-prior-art.md): copy Aeneas (opaque `Result`, `loop.spec` with invariant and measure); unchecked C# overflow wraps rather than erroring; ship our own contract class; differential testing needs proof-hygiene checks alongside it; no source-level C# translator exists, the nearest being LeanCIL (IL-level)
- [Install Lean (elan) and confirm a hello-world Lake project builds](issues/05-install-lean.md): Lean v4.35.0 via elan is the default here; an `Int32` `clamp` postcondition proves with `grind` or with `simp`+`omega` in about 0.4 s cold; Lake rebuilds by content hash; raw `grind` failures print unreadable `BitVec` goals
- [Walking skeleton: `Clamp` end to end](issues/06-walking-skeleton.md): works under `dotnet build` (about 1 s of Lean per project, errors land on `[Ensures]`); the real risks are user experience: weak contracts, unreadable failures, brittle text scraping
- [Exact .NET `decimal` semantics](issues/19-decimal-semantics.md): per-operation spec from `DecCalc.cs`, validated on 3M pairs per operation; one shared half-even `fit` rule; zero-sign and scale quirks; found a real x86-64 `%` bug

## Not yet specified

- A Lean language-server integration for incremental in-IDE proof checking (the ambitious follow-on to the build-time task).
- Counterexamples for failed obligations (Lean `plausible`, or running the C# on random inputs). High priority once diagnostics exist.
- Caching and incremental re-proving of unchanged obligations.
- An opt-in for modular verification (callers rely on the callee's contracts instead of unfolding it).
- What the trusted prelude contains, and how its models are themselves validated.
- A `[MayThrow]`-style opt-out from absence-of-runtime-errors obligations.
- How companion proofs opt into Mathlib, and what that costs in CI.
- Null: nullable reference types and how null is handled.
- AI-assisted proof search for companion proofs.
- How Lake handles incremental rebuilds of regenerated `.lean` files at scale (it does rebuild by content hash, so rewriting identical output is free), and races when several projects trigger the first toolchain install at once.
- Contract-strength checking: mutate a verified method and confirm that some obligation fails. In the walking skeleton, a swapped-branch bug passed two of its three contracts. Could reuse mutation-testing tooling.
- Proof performance: case-heavy decimal proofs need a raised heartbeat budget (the bill split takes about 10 s), and timeouts on false-but-hard goals slow down failing builds.
- More decimal lemma families (other precisions, variable × variable), and whether a C# `Contract.Precision(x, 2)`-style annotation should replace `Math.Round(x, 2) == x`.
- Proof resource limits: parallel elaboration of many hard 64-bit obligations reached 16 GB. Elaborating sequentially under a budget, with per-obligation timeouts and caching, is needed at library scale.
- The CI story: Lean toolchain caching and build times.

## Out of scope

- A deep embedding or formal semantics of C# in Lean. Translator trust comes from differential testing instead.
- Culture-sensitive string operations (`CompareTo`, default string ordering, Unicode character classes): .NET's culture and Unicode tables can't be modelled faithfully, so the analyzer rejects them ([strings research](issues/03-strings-collections.md)).
- Heap mutation and mutable classes, `float`/`double`, async, I/O, reflection, `unsafe`.
