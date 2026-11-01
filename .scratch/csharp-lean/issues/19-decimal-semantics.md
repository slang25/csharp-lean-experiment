# Exact .NET `decimal` semantics

Type: research
Status: resolved
Blocked by: —

## Question

What exactly does .NET's `System.Decimal` do? Cover: its representation (sign, 96-bit mantissa, scale 0–28, negative zero); the result scale and rounding rule of `+ - * / %`; when `OverflowException` and `DivideByZeroException` are thrown; value equality and comparison across scales; `Math.Round`/`decimal.Round` with each `MidpointRounding` mode; `Truncate`/`Floor`/`Ceiling`; conversions to and from integer types; and literal encoding. Work from `Decimal.DecCalc.cs` in dotnet/runtime. Also cover prior art: Ada/SPARK decimal fixed-point types and any Coq/Lean/Isabelle formalisation of decimal arithmetic.

## Context

Findings: branch `research/decimal-semantics`, file `research/decimal-semantics.md` (research agent started 2026-10-31).

## Answer

Resolved 2026-10-31. Full spec: branch `research/decimal-semantics` (commit `30c1e6f`), file `research/decimal-semantics.md`. The rules are from dotnet/runtime `main` @ `591622c6` and were checked by a BigInteger reference model against .NET 10/11 on 3M random pairs per operation.

- **Representation:** (sign, m < 2^96, s ≤ 28). It is not canonical (1.0 ≠ 1.00 structurally), and negative zero is never normalised away.
- **Rounding:** every operation shares one rule, `fit`: the largest scale at which rounding the exact value half-to-even still fits in 96 bits. Rounding happens once, never twice. If nothing fits, it throws `OverflowException`.
- **`+` and `-`:**
  - Scale is max(sa, sb), reduced only by `fit`.
  - A zero result takes the sign of the operand with the smaller scale.
  - If that smaller-scale operand is zero, the other operand is returned unchanged.
- **`*`:** scale is sa+sb, then `fit` capped at 28. There are special zero and small-mantissa paths.
- **`/`:** dividing by zero throws. If the result is exact at the natural scale it keeps that scale; otherwise it is `fit(|a|/|b|, 28)` with all trailing zeros stripped.
- **`%`:** exact, with the dividend's sign. If |a| < |b|, `a` is returned unchanged.
- **Comparison:** by value only.
- **`Round`:** six modes, all exact integer rules. It keeps the sign on a zero result and leaves the value unchanged when sa ≤ k.
- **Conversions:** `(int)`/`(long)` truncate and throw on overflow, even inside `unchecked`.
- **Literals:** the literal's scale is kept, except that Roslyn emits a scale-0 zero as +0, so `-0m` runs as +0.
- **A .NET bug found:** on x86-64, `%` sometimes throws `OverflowException` when the remainder is representable. The research gives an exact predicate for when. On ARM64 the same path probably returns a wrong remainder silently. No upstream issue exists.
- **Prior art:** Ada/SPARK decimal fixed point uses one fixed scale per type. Flocq and the Lean float libraries don't match .NET's 96-bit-binary/decimal-exponent hybrid.
