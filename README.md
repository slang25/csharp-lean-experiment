<img src="assets/icon.svg" width="64" height="64" alt="">

# csharp-lean-experiment

**Can C# methods be proven correct as part of `dotnet build`, without the developer writing any Lean?**

This repo is an experiment toward **LeanVerify**, a planned open-source NuGet tool. You mark a method
`[LeanVerify]` and write its contract in plain C#. The tool translates the method into
[Lean 4](https://lean-lang.org), tries to prove the contract automatically, and reports anything it
can't prove as an ordinary compiler error on your C#, with a counterexample where it can find one.

> **Status: research prototype.** Everything under [`prototype/`](prototype/walking-skeleton) is a
> throwaway walking skeleton. It works end to end, but it isn't packaged or stable and only covers a
> small, pure subset of C#. The goal of the experiment is a v1 spec, written up as the
> [map](.scratch/csharp-lean/map.md).

## Example

Contracts are plain C#: `Contract.Requires(...)` for preconditions, and predicate methods named in
`[Ensures(...)]` for postconditions. Every method also carries an implicit obligation: it must never
throw or overflow unexpectedly. Here is part of
[`samples/Finance.Caught/Billing.cs`](prototype/walking-skeleton/samples/Finance.Caught/Billing.cs):

```csharp
using LeanVerify;

public static class Billing
{
    // Bug: no guard for an empty basket, so this divides by zero.
    [LeanVerify]
    public static decimal AveragePerOrder(decimal totalSpend, int orders)
    {
        Contract.Requires(0m <= totalSpend && totalSpend <= 1_000_000_000m);
        return totalSpend / orders;
    }

    // Banker's rounding surprise: Math.Round defaults to ToEven, so 0.125 rounds *down* to 0.12.
    [LeanVerify]
    [Ensures(nameof(HalfCentRoundsUp))]
    public static decimal ToCents(decimal amount)
    {
        Contract.Requires(0m <= amount && amount <= 1_000_000m);
        return Math.Round(amount, 2);
    }

    static bool HalfCentRoundsUp(decimal amount, decimal result) => result - amount > -0.005m;
}
```

`dotnet build` reports (captured output, Lean theorem names trimmed):

```text
Billing.cs(28,16): error LV0006: Could not prove this never throws: decimal '/' may throw
    (DivideByZeroException). Counterexample (confirmed by running the model): totalSpend = 0m, orders = 0
Billing.cs(33,6): error LV0001: Postcondition 'HalfCentRoundsUp' of 'ToCents' could not be proven.
    Counterexample (confirmed by running the model): amount = 0.005m
```

Adding `Contract.Requires(orders >= 1)` and fixing the rounding makes the build go green. In
[`samples/Finance.Proven`](prototype/walking-skeleton/samples/Finance.Proven/Billing.cs), all 16 of
16 obligations are proven, in about 20 s of Lean.

Behind the scenes, each method becomes a Lean function returning a `Result` value, so throwing is
explicit, and each obligation becomes a theorem. The generated Lean lands in `obj/`:

```lean
def Samples.Billing.AveragePerOrder (totalSpend : Dec) (orders : Int32) : Result Dec := do
  D.div totalSpend (Dec.ofInt32 orders) 4

theorem Samples.Billing.AveragePerOrder.safe_s4_divideByZero ... (hpre : ... requires totalSpend orders = .ok true) :
    Samples.Billing.AveragePerOrder totalSpend orders ≠ .error ⟨.divideByZero, 4⟩ := by
  lv_auto
```

## How it works

```text
C# project ──dotnet build──▶ MSBuild target (after CoreCompile)
                                 │
                                 ▼
                     leanverify: rebuild the Roslyn compilation,
                     translate IOperation trees to Lean defs + theorems
                                 │
                                 ▼
                     lake build (proofs by grind / simp / omega)
                                 │
                                 ▼
                     failures mapped back to C# as `error LVxxxx` diagnostics,
                     with counterexamples checked by running the Lean model
```

- **Faithful semantics.** `int` arithmetic wraps exactly as C# does, `checked` throws, and `decimal`
  uses a Lean model checked bit-for-bit against .NET. An "obvious" contract like
  `Increment(x) > x` fails at `x = int.MaxValue`.
- **Hunt mode, with no annotations.** `leanverify --hunt <src>` points the tool at an existing library
  and checks every in-subset public method for runtime errors, with no contracts written.
- **Translator trust.** The generated Lean is run with `#eval` and compared against .NET on the same
  inputs (differential testing).

## Results so far

- **Real bug found:** in NodaMoney, `FastMoney.Negate` returns a negative amount for `long.MinValue`
  ticks. Hunt mode found it with zero annotations, and NodaMoney's own tests, a typical unit test and
  FsCheck all missed it. See the [report](prototype/walking-skeleton/corpus/nodamoney-report.html) and
  the [failing test](prototype/walking-skeleton/corpus/nodamoney/failing-test).
- **Real libraries checked, with every alarm explained and no bugs found:**
  [NodaTime](prototype/walking-skeleton/corpus/nodatime) (110 entry points) and
  [FixedMath.Net](prototype/walking-skeleton/corpus/fixedmath) (27 alarms, each triaged).
- **Bake-off against testing:** we seeded 8 bugs into a pricing module, and an independent tester's
  unit tests caught all 8. LeanVerify caught 7 and proved the 3 correct methods. The miss was a
  contract weaker than its doc comment. See the [bake-off](prototype/walking-skeleton/bakeoff).
- **Honest limits:**
  - **Small subset.** Only 1.4–12% of methods in typical libraries are in reach today.
  - **Failures leak Lean.** Failed proofs often end in raw `BitVec` goals.
  - **Timeouts look like findings.** Proof timeouts are reported like real alarms.
  - **Weak contracts pass.** A contract weaker than intended passes without complaint.

  The [experience logs](prototype/walking-skeleton/corpus/fixedmath/experience-log.md) list every
  friction point.

## What's in the repo

| Path | What it is |
|---|---|
| [`prototype/walking-skeleton/src/LeanVerify.Tool`](prototype/walking-skeleton/src/LeanVerify.Tool) | The translator and CLI: Roslyn → Lean, `lake build`, diagnostics, scan and hunt modes |
| [`prototype/walking-skeleton/src/LeanVerify.Tool/lean`](prototype/walking-skeleton/src/LeanVerify.Tool/lean) | Lean prelude: the `Result` monad, the faithful `decimal` model and its proved lemmas |
| [`prototype/walking-skeleton/src/LeanVerify.Contracts`](prototype/walking-skeleton/src/LeanVerify.Contracts/Contracts.cs) | The C# contract API: `[LeanVerify]`, `[Ensures]`, `Contract.Requires` |
| [`prototype/walking-skeleton/build/LeanVerify.targets`](prototype/walking-skeleton/build/LeanVerify.targets) | MSBuild integration that runs the tool after compilation |
| [`prototype/walking-skeleton/samples`](prototype/walking-skeleton/samples) | Pairs of passing and failing sample projects: `Clamp`, `Phase2` (records, recursion), `Finance` (decimal), `Unsupported` |
| [`prototype/walking-skeleton/decimal`](prototype/walking-skeleton/decimal) | Differential test of the Lean `decimal` model against .NET |
| [`prototype/walking-skeleton/diffcheck`](prototype/walking-skeleton/diffcheck) | Differential test of the generated Lean against .NET |
| [`prototype/walking-skeleton/regressions`](prototype/walking-skeleton/regressions) | Regression checks for the translator's soundness fixes |
| [`prototype/walking-skeleton/bakeoff`](prototype/walking-skeleton/bakeoff) | LeanVerify against unit, FsCheck, CsCheck and Stryker on a seeded-bug pricing module |
| [`prototype/walking-skeleton/corpus`](prototype/walking-skeleton/corpus) | Runs on real libraries (NodaTime, NodaMoney, FixedMath.Net, Protobuf): scans, hunts, triage tests, experience logs |
| [`.scratch/csharp-lean/map.md`](.scratch/csharp-lean/map.md) | The map: settled design premises, decisions so far, and open questions |
| [`.scratch/csharp-lean/issues`](.scratch/csharp-lean/issues) | Research and prototype tickets, with findings recorded in each |
| [`GLOSSARY.md`](GLOSSARY.md) and [`docs/adr`](docs/adr) | Domain vocabulary and architecture decisions, such as the [shallow monadic embedding](docs/adr/0001-shallow-monadic-embedding.md) and [faithful semantics](docs/adr/0002-faithful-semantics-by-default.md) |

The `*.html` reports are self-contained. Download one and open it in a browser; GitHub shows them as
source.

## Trying it

You need the .NET 10 SDK and Lean v4.35.0 via [elan](https://github.com/leanprover/elan) (`lean` and
`lake` on `PATH`).

```sh
cd prototype/walking-skeleton
dotnet build src/LeanVerify.Tool       # the samples' build target runs this tool
dotnet build samples/Clamp.Failing     # fails with LV diagnostics and counterexamples
dotnet build samples/Finance.Proven    # all obligations proven
./run-demo.sh                          # builds every sample from clean, renders report/report.html
```

The first build fetches Lean dependencies and takes longer. After that, Lake rebuilds only what
changed.

## Related work

The closest project is [LeanCIL](https://github.com/NethermindEth/LeanCIL), from Nethermind. It
verifies compiled .NET IL against an explicit CIL semantics in Lean, with kernel-checked extraction.
This repo works at the source level instead (Roslyn `IOperation`), so failures point at C# and the
goals stay closer to the code. It trusts the translator through differential testing rather than a
formal semantics. Other prior art (Aeneas, Hax, Verus, Dafny, SPARK) is surveyed in
[the prior-art ticket](.scratch/csharp-lean/issues/01-prior-art.md).
