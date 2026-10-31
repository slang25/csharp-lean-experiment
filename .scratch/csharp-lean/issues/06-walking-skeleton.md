# Walking skeleton: `Clamp` end to end

Type: prototype
Status: claimed
Blocked by: 04, 05

## Question

Can one trivial verified method (`static int Clamp(int x, int lo, int hi)` with `Requires(lo <= hi)` and an `Ensures` predicate) go all the way through `[LeanVerify]` → Roslyn → generated `.lean` → `lake build` → pass/fail reported as a C# diagnostic at the contract's location? What does the cheapest real pipeline look like, and which risks does it expose?

## Comments

- 2026-10-31: AFK build done, waiting for Stu's assessment before resolution. Prototype on branch `prototype/walking-skeleton` in `prototype/walking-skeleton/`. Run `run-demo.sh` to rebuild everything and regenerate `report/report.html`. Report published at https://stu-devbox.mongoose-escalator.ts.net/share/2026-10-31-1622-leanverify-walking-skeleton.html.
  - **Draft verdict:** the pipeline works end to end in about 1 s of Lean time per project. The risks it exposed are user experience, not plumbing:
    - unreadable `grind` failures (about 1,200 log lines for 4 failures);
    - contracts too weak to catch a swapped-branch bug;
    - Lake's text output is brittle to scrape (use `--json`).
