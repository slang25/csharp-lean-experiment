# Walking skeleton: `Clamp` end to end

Type: prototype
Status: resolved
Blocked by: 04, 05

## Question

Can one trivial verified method (`static int Clamp(int x, int lo, int hi)` with `Requires(lo <= hi)` and an `Ensures` predicate) go all the way through `[LeanVerify]` → Roslyn → generated `.lean` → `lake build` → pass/fail reported as a C# diagnostic at the contract's location? What does the cheapest real pipeline look like, and which risks does it expose?

## Comments

- 2026-10-31: AFK build done, waiting for Stu's assessment before resolution. Prototype on branch `prototype/walking-skeleton` in `prototype/walking-skeleton/`. Run `run-demo.sh` to rebuild everything and regenerate `report/report.html`. Report published at https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-1622-leanverify-walking-skeleton.html.
  - **Draft verdict:** the pipeline works end to end in about 1 s of Lean time per project. The risks it exposed are user experience, not plumbing:
    - unreadable `grind` failures (about 1,200 log lines for 4 failures);
    - contracts too weak to catch a swapped-branch bug;
    - Lake's text output is brittle to scrape (use `--json`).

## Answer

Resolved 2026-10-31. Stu assessed the report and accepted the verdict. Prototype: branch `prototype/walking-skeleton`, directory `prototype/walking-skeleton/`. [Report](https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-1622-leanverify-walking-skeleton.html).

**Yes: the cheapest real pipeline works.**
- **Pipeline:** an MSBuild target after `CoreCompile` writes `@(CscCommandLineArgs)` to an rsp file. `leanverify` rebuilds the exact Compilation from it, translates `IOperation` into Lean defs plus one theorem per `[Ensures]`, writes a Lake project in `obj/`, runs `lake build`, and maps errors back by theorem line range. Results are canonical `LV0001` errors on the `[Ensures]` attribute, with `LV0002` for unsupported code and `LV0003` for translator bugs.
- **Tooling:** a plain `Exec` with `IgnoreExitCode` is enough. Lean adds about 1 s per small project.
- **Proofs:** one generic tactic (`simp only [defs] at *; repeat' split; all_goals grind`) proved every true obligation, including a caller that unfolds its callee.

**Risks exposed (user experience, not plumbing):**
1. Contracts can be too weak to catch a bug. A swapped-branch bug passed 2 of its 3 contracts. Contract-strength checking is now in the fog.
2. Raw `grind` failures are unreadable (about 1,200 log lines for 4 failures), so diagnostics need counterexamples or rendered goals.
3. Scraping Lake's text output is brittle. Its error format differed from what the research expected, so the tool should consume `--json`.

**MSBuild traps confirmed:**
- `IntermediateOutputPath` must be resolved inside the target.
- The rsp file must be rewritten only when `@(CscCommandLineArgs)` is non-empty.
