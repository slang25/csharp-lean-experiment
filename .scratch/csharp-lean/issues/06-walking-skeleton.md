# Walking skeleton: `Clamp` end to end

Type: prototype
Status: claimed
Blocked by: 04, 05

## Question

Can one trivial verified method (`static int Clamp(int x, int lo, int hi)` with `Requires(lo <= hi)` and an `Ensures` predicate) go all the way through `[LeanVerify]` → Roslyn → generated `.lean` → `lake build` → pass/fail reported as a C# diagnostic at the contract's location? What does the cheapest real pipeline look like, and which risks does it expose?
