# Install Lean (elan) and confirm a hello-world Lake project builds

Type: task
Status: resolved
Blocked by: —

## Question

Install elan and a pinned Lean 4 toolchain on this box, then create and `lake build` a throwaway Lake project that proves a trivial `omega` theorem over `Int32`. Record the versions, install paths and build timings later tickets depend on.

## Comments

- 2026-10-31: the research for **Lean 4 fixed-width integers and how well the automation handles them** has already installed elan 4.2.4 into `~/.elan`, with toolchain `leanprover/lean4:v4.35.0`. What's left is the hello-world Lake project with an `Int32` `omega`/`grind` theorem, plus recording timings.

## Answer

Resolved 2026-10-31. Asset: [assets/lean-hello](../assets/lean-hello) (a Lake project; `.lake/` is gitignored).

- **Toolchain:** elan 4.2.4 in `~/.elan` (3.0 GB including the toolchain), with default toolchain `leanprover/lean4:v4.35.0` (Lake 5.0.0). `~/.profile` now sources `~/.elan/env`. Non-login shells need `export PATH=$HOME/.elan/bin:$PATH`.
- **Proofs:** an `Int32` `clamp` (the walking skeleton's shape) is proven twice, once with `split; grind` and once with `simp only [Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt]` followed by `omega`. Both depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), so there is no `sorry`. `#eval` runs the definition.
- **Timings:**
  - Cold `lake build`: 0.43 s, about 500 MB peak RSS. The file itself takes about 0.2 s.
  - A content edit rebuilds in 0.22 s. A `touch` alone doesn't trigger a rebuild, because Lake tracks content hashes rather than modification times. That partly answers the fog item about rebuilding regenerated files.
- **Failure output:** `theorem (x : Int32) : x + 1 > x := by grind` fails as it should, because faithful semantics has `MaxValue + 1` wrap. But `grind` reports the unsolved goal in raw `BitVec`/`toNat % 4294967296` terms. That is unreadable for a C# user and is evidence for **Mapping Lean failures back to C# diagnostics and proof stubs**.
