# Target corpus: what real C# must v1 verify to be useful?

Type: prototype
Status: open
Blocked by: —

## Question

Which real-world C# should v1 be judged against? Scan a handful of real codebases (e.g. `System.Private.CoreLib`'s `BinaryPrimitives`/`BitOperations`/`Math`, Google.Protobuf encoding helpers, NodaTime, a finance/money library) with Roslyn. Measure what fraction of methods fall inside the current and the planned v1 pure subset, and which missing feature blocks the most code. Then pick 10–20 concrete methods, including decimal finance calculations, as the v1 benchmark the rest of the map is judged against.

## Comments

- 2026-10-31: corpus measured (NodaTime, NodaMoney, Google.Protobuf), compiled straight from source with Roslyn. [Report](https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-2042-leanverify-corpus-round2.html).
  - **Methods in the subset:** NodaTime 6.7% (from 0.3% after adding the object model), NodaMoney 3.3%, Protobuf 1.4%.
  - **Top blockers:** strings, generics, mutable classes (mutation plus loops), arrays and caches. NodaMoney needs its package dependencies resolved before it can be judged.
  - **Still open:** picking the 10–20 benchmark methods.
