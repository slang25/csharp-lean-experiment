# Target corpus: what real C# must v1 verify to be useful?

Type: prototype
Status: open
Blocked by: —

## Question

Which real-world C# should v1 be judged against? Scan a handful of real codebases (e.g. `System.Private.CoreLib`'s `BinaryPrimitives`/`BitOperations`/`Math`, Google.Protobuf encoding helpers, NodaTime, a finance/money library) with Roslyn. Measure what fraction of methods fall inside the current and the planned v1 pure subset, and which missing feature blocks the most code. Then pick 10–20 concrete methods, including decimal finance calculations, as the v1 benchmark the rest of the map is judged against.
