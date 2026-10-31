# Modelling .NET strings and collections faithfully in Lean

Type: research
Status: resolved
Blocked by: —

## Question

How should .NET `string` (UTF-16 code units, ordinal comparison, surrogates), `ImmutableArray<T>`, `ReadOnlySpan<T>`, arrays, `T?` (nullable value types) and enums be modelled faithfully in Lean 4 core/Std? Cover `Array`/`List`/`Vector`/`ByteArray`, Lean's `String` vs a `UInt16` array, the available lemmas and automation, and how other verifiers (Dafny's `seq<char>`, Aeneas slices) model the same things.

## Context

Findings: branch `research/strings-collections`, file `research/strings-collections.md` (research agent started 2026-10-31).

## Answer

Resolved 2026-10-31. Full findings: branch `research/strings-collections` (commit `971b2e7`), file `research/strings-collections.md`. The Lean sketches in it were not compiled.

- **`string`:** a structure holding `Array UInt16` plus a length bound. Lean `String` is wrong in three ways: it holds scalars only, its length isn't the UTF-16 count, and its ordering differs from .NET ordinal order. Literals are emitted as raw code units taken from Roslyn.
- **`char`:** `UInt16`. Lean's `Char.isAlpha` and similar are ASCII-only, so .NET character-class functions stay abstract or out of v1.
- **String comparison:** only `==`, `Equals` and the explicitly ordinal APIs are translated. Culture-sensitive comparison (`CompareTo`, default `OrderBy(s => s)`) is rejected. For `CompareOrdinal`, proofs may rely only on the sign.
- **Arrays:** a bounded `Array α` structure. Indexing is `xs[i]?` mapped to `Result.fail`, never `xs[i]!`. Reference `==` is rejected.
- **`ImmutableArray<T>`:** `Option (CsArray α)`, so `default(...)` can be represented. Its exception type depends on which overload binds, and reference `==` is rejected.
- **`ReadOnlySpan<T>`:** a value copy. `Slice` is a bounds check plus `extract`. Span `==` is rejected.
- **`T?`:** `Option α` with every C# lifted operator written out by hand (in C#, `null < 3` is false). `bool?` `&`/`|` get an explicit truth table.
- **Enums:** a wrapper around the underlying integer, never an `inductive`, because any underlying value is legal so `switch` must not be provably exhaustive.
- **Prior art:** no other verifier offers a UTF-16 model to copy. Keep bounds as structure fields, not subtypes, because Aeneas found subtypes break recursive types.
- **Lemma coverage:** `List` is the richest (about 2984 lemmas, 797 tagged for `grind`), then `Array` (about 1830).
