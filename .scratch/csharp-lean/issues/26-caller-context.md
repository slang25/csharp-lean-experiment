# Caller context for zero-annotation checking

Type: grilling
Status: open
Blocked by: 25

## Question

Zero-annotation checking of internal helpers raises alarms that their callers make impossible. About 40 of NodaTime's false positives were like this. One `IsLeapYear` counterexample was genuine at the method level but unreachable, because public years cap at 9999. Which approach? (a) Check only public entry points, unfolding internal callees (the transparent-call default). (b) Infer helper preconditions from all call sites. (c) Report helper findings only when a confirmed counterexample is reachable from public API, by searching or executing through public factories. What does each do to soundness, noise and proof cost?
