# Locally owned arrays and spans that are mutated

Type: grilling
Status: open
Blocked by: 09

## Question

Can arrays and spans that a verified method allocates (or receives as a writable buffer) be modelled as values, as Aeneas does for Rust, so encoders and parsers that fill buffers are in scope? Settle how ownership and aliasing are established in C#, how `Span<T>` writes into caller buffers are treated, and how this interacts with loop translation.
