# LeanVerify on NodaTime, re-run with operators and constructors: experience log

NodaTime at `3d29052`, tool at `58afe8d` with no changes. Friction already in
`../fixedmath/experience-log.md` isn't repeated, except where this run adds something. Severity is how much
this would hurt a real user.

| # | Severity | What happened |
|---|---|---|
| 1 | **high** | LV0010 hides timeouts. 15 of the 23 "documented exception (intended)" lines are heartbeat timeouts, not failed proofs with a reachable fault. One of them, `Period.cs:908`, can't throw at all, yet it's labelled intended. The label comes from the exception type alone, so the output can't separate "documented and reachable" from "not proven". |
| 2 | high | "110 verified method(s)" overstates it. 55 of the 110 entry points have no fault sites, so they generate no obligations. Going from 55 to 110 methods left obligations at 31. |
| 3 | high | Exit code 1 with no errors. The plain run reports only `info` lines, but any failed obligation counts, including documented ones, so CI and `job wait` see a failure. |
| 4 | medium | Hunt doesn't list its entry points. Separating old from new meant writing a separate Roslyn lister and joining it to `scan.json` (`results/entry-points.json`). |
| 5 | medium | Hunt doesn't report per-obligation outcomes (fixedmath #16). The comparison across runs had to join `sourcemap.json` to `lake.log`. Lean names also change between runs (`safe_s11` became `safe_s26`), so the join has to key on C# location. |
| 6 | medium | Invariants are never established here. `checkInv` appears 0 times in the generated Lean: no translated method constructs an `Offset`, `Duration`, `Instant` or `LocalTime`. So there were no LV0008 obligations, and all four invariants are pure assumptions, backed only by tests. |
| 7 | medium | A wrap is still worded "Could not prove this never throws" (fixedmath #18). `NanosecondsBetween` has no way to throw there. |
| 8 | low | Most of the run goes on timeouts, by my estimate. Lean took 710–903 s per run, and 15 obligations ran to the heartbeat limit. Lean doesn't report per-theorem time, so I haven't measured the split. |
| 9 | positive | No OOM at the 8 GB cap. The highest memory I sampled was 1.9 GB, about a third of the way through a strict run; no peak was recorded. Scan took about 4 s. |
| 10 | positive | One line of spec cleared the only strict alarm, with no change elsewhere: plain results were identical. |

## Tool fixes made

None were needed, so the sample counts weren't re-measured. The tool source is unchanged from `main`.

## Spec change

`corpus/specs/NodaTime.Invariants.cs` gains `LocalTimeIsInRange`. Tests are in
`triage-tests/Triage/AlarmTriage.cs` (`LocalTimeInvariant`), because `LocalTime`'s constructor has only a Debug check.
