# Faithful integer semantics by default; idealisation is an opt-in obligation

Verified methods are reasoned about with C#'s real fixed-width behaviour (wrapping or throwing overflow, truncating division), not with mathematical integers, even though this makes proofs harder. A user may opt into idealisation to reason with `Int`. When they do, the no-overflow assumption becomes a proof obligation and is never silently assumed, so a proof can never be about a different program from the one that runs.
