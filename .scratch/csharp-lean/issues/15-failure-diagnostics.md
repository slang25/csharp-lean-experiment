# Mapping Lean failures back to C# diagnostics and proof stubs

Type: grilling
Status: open
Blocked by: 06

## Question

When an obligation fails, what does the user see? Covers mapping Lean errors and unsolved goals back to C# source locations, pretty-printing goals in C#-ish terms, generating a companion-proof stub with the goal already stated, and distinguishing a failed proof from a translation bug or a toolchain error.

## Comments

- 2026-10-31 (from **Install Lean**): a failing `grind` on `x + 1 > x` over `Int32` prints its goal as `BitVec` `msb` and `toNat % 4294967296` facts. Raw `grind` output is not presentable, so the diagnostic needs its own rendering. A concrete counterexample (`x = 2147483647`) would say far more.
- 2026-10-31 (from the **Walking skeleton**): 4 failing obligations produced about 1,200 lines of `lake.log`, and the diagnostic can only say "`grind` failed". Lean's messages come out as `error: Generated.lean:L:C: msg`, and Lake already runs `lean --json`, so consume structured messages rather than scraping text.
