# How idealisation is spelled and which obligations it generates

Type: grilling
Status: open
Blocked by: 02, 08

## Question

How does a user opt a verified method (or a region of it) into reasoning with mathematical integers? Which obligations does idealisation generate (no overflow at each operation?), and how does it interact with C#'s `checked`/`unchecked` contexts and with absence-of-runtime-errors obligations?

## Comments

- 2026-10-31 (from **Prior art**): unchecked C# overflow is defined wrapping behaviour, not an error, so under faithful semantics it is not a runtime-error obligation. Verus and Code Contracts offer an optional "unintended overflow" check, which may be what idealisation really is. Also settle whether contract expressions use mathematical integers (SPARK, Verus).
