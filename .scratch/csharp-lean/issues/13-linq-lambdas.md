# Translating LINQ and lambdas

Type: grilling
Status: open
Blocked by: 07

## Question

How do lambdas, closures and LINQ operators (`Select`, `Where`, `Aggregate`, `Sum`, `Any`/`All`…) translate? Do they become Lean higher-order functions over `List`/`Array` with prelude models? How is the `Result` monad threaded through lambdas, and what happens with overflow in `Sum`?
