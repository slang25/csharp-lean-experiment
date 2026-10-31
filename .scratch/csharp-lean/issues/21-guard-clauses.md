# Guard clauses and intentional throws

Type: grilling
Status: open
Blocked by: —

## Question

How are deliberate throws treated? Covers `if (x < 0) throw new ArgumentOutOfRangeException(...)`, `ArgumentNullException.ThrowIfNull` and similar. Are they preconditions, documented exceptional postconditions, or faults that need obligations? Real code is full of them, and "never throws" becomes noise if they are flagged.
