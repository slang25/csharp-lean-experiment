# Caller context for zero-annotation checking

Type: grilling
Status: open
Blocked by: 25

## Question

Zero-annotation checking of internal helpers raises alarms that their callers make impossible. About 40 of NodaTime's false positives were like this. One `IsLeapYear` counterexample was genuine at the method level but unreachable, because public years cap at 9999. Which approach? (a) Check only public entry points, unfolding internal callees (the transparent-call default). (b) Infer helper preconditions from all call sites. (c) Report helper findings only when a confirmed counterexample is reachable from public API, by searching or executing through public factories. What does each do to soundness, noise and proof cost?

## Comments

- 2026-10-31: prototyped option (a): check public entry points only, unfolding internal helpers.
  - **Result:** combined with type invariants, NodaTime goes from 89 alarms to 0 unexplained. That's 8 proven and 23 documented (`<exception cref>`), with no false positives. 55 public methods were checked.
  - **Cost:** helpers reachable only through public methods outside the subset aren't checked at all.
