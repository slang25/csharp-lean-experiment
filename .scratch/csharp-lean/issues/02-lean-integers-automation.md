# Lean 4 fixed-width integers and how well the automation handles them

Type: research
Status: resolved
Blocked by: —

## Question

What does current Lean 4 core/Std offer for modelling C#'s `int`, `long`, `uint`, `ulong`, `byte`, `short` faithfully? Cover `Int32`/`Int64`/`UInt*`/`BitVec`: wrapping semantics, truncating division and remainder, shifts, conversions. How well do `omega`, `simp`, `grind`, `decide` and `bv_decide` handle goals over them? How do you move between a fixed-width value and `Int`/`Nat` (`toInt`, overflow predicates)? Which Lean version should we pin, and what has been stable recently?

## Context

Findings: branch `research/lean-integers-automation`, file `research/lean-integers-automation.md` (research agent started 2026-10-31).

## Answer

Resolved 2026-10-31. Full findings, including the table mapping C# operations to Lean and about 45 experiments: branch `research/lean-integers-automation` (commit `7e7309f`), file `research/lean-integers-automation.md`.

- **Mapping:** map C# integers onto core `Int8..Int64` / `UInt8..UInt64`, which are built on `BitVec`. Wrapping `+ - * neg` and truncating signed `/ %` match C# unchecked arithmetic.
- **Mismatches the translator must guard:**
  - Lean defines `x/0 = 0` and `x%0 = x`, but C# throws.
  - In Lean, `MinValue / -1` gives `MinValue`, but .NET throws, so guard it in both `checked` and `unchecked` code.
  - C# promotes `byte`/`sbyte`/`short`/`ushort` to `int` before doing arithmetic.
  - C# `>>>` on a signed operand needs a round trip through the unsigned type.
  - Shift counts already match C#'s masking.
- **`checked` code:** has to be built from the `BitVec` overflow predicates (`saddOverflow`, `smulOverflow`, `sdivOverflow`, …), which have no-overflow simp lemmas. Lemmas into `Int` exist for every operation.
- **Idealisation:** must use `Int.tdiv`/`Int.tmod`, because Lean's `Int` `/` and `%` are Euclidean.
- **Automation:**
  - `grind` (v4.35+) proves linear no-overflow and bounds goals over the fixed-width types, but not nonlinear ones.
  - `omega` handles the idealised `Int` obligations, but needs a `simp only` step first before it can work on fixed-width goals.
  - `bv_decide` is good for bitwise goals, but times out on 32/64-bit multiplication and division (enabling its `acNf` option helps) and adds a compiler-trust axiom.
- **Pin:** `leanprover/lean4:v4.35.0` (stable, 2026-10-12). Plan to move to v4.36 for its `grind` improvements. The integer API has been stable since v4.15–v4.21.
