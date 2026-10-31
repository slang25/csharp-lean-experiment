# How to treat the .NET x86-64 decimal `%` bug

Type: grilling
Status: open
Blocked by: 19

## Question

On x86-64, .NET's `decimal % decimal` sometimes throws `OverflowException` although the remainder is representable (exact predicate in the decimal research, §5.1). On ARM64 the same code path probably returns a *wrong remainder* silently. Should the Lean model (a) fault exactly when x64 .NET does, so "never throws" proofs must rule it out; (b) stay exact and document `%` as unverifiable on .NET; or (c) reject `decimal %` in the pure subset until it's fixed upstream? And should the bug be reported to dotnet/runtime, which is an outward-facing action needing Stu's go-ahead?
