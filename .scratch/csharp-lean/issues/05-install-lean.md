# Install Lean (elan) and confirm a hello-world Lake project builds

Type: task
Status: open
Blocked by: —

## Question

Install elan and a pinned Lean 4 toolchain on this box, then create and `lake build` a throwaway Lake project that proves a trivial `omega` theorem over `Int32`. Record the versions, install paths and build timings later tickets depend on.

## Comments

- 2026-10-31: the research for **Lean 4 fixed-width integers and how well the automation handles them** has already installed elan 4.2.4 into `~/.elan`, with toolchain `leanprover/lean4:v4.35.0`. What's left is the hello-world Lake project with an `Int32` `omega`/`grind` theorem, plus recording timings.
