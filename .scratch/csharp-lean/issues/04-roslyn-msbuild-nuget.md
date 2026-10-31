# What Roslyn analyzers, MSBuild tasks and NuGet packaging allow, including bootstrapping Lean

Type: research
Status: resolved
Blocked by: —

## Question

What constraints and capabilities shape the .NET side of the tool? Cover Roslyn analyzers vs source generators (what they can do, how to share semantic models, the netstandard2.0 constraint, IOperation vs syntax trees as translation input); MSBuild tasks that spawn external processes and emit diagnostics with C# file/line locations; packaging an analyzer, a build task and a `dotnet tool` in one NuGet package; and how a NuGet package could bootstrap or locate a pinned Lean toolchain (elan) on dev machines and CI.

## Context

Findings: branch `research/roslyn-msbuild-nuget`, file `research/roslyn-msbuild-nuget.md` (research agent started 2026-10-31).

## Answer

Resolved 2026-10-31. Full findings and an architecture sketch: branch `research/roslyn-msbuild-nuget`, file `research/roslyn-msbuild-nuget.md`. Key claims were checked experimentally against SDK 11 rc1.

- **Analyzer:** reports diagnostics only. RS1035 bans I/O and starting processes, so it can never run Lean. It targets netstandard2.0 and has no Workspaces dependency.
- **Source generator:** can't write `.lean` files. Use one only to inject the `[LeanVerify]` attribute (marked `[Embedded]`).
- **Translation input:** `IOperation`. It is resolved but not lowered, records whether arithmetic is checked, and marks unsupported constructs explicitly as `None`/`Invalid`. The analyzer and translator share one whitelist.
- **Getting the Compilation:** rebuild it from `@(CscCommandLineArgs)` (`ProvideCommandLineArgs=true`), not `MSBuildWorkspace`. The experiment reproduced the exact Compilation, including 8 generators. Watch out: the item is empty when `CoreCompile` is skipped as up to date.
- **Pipeline:** a thin `ToolTask` launches a separate `leanverify` process. It emits `.lean` files to `obj/`, runs `lake build`, and maps Lean positions back through a source map. Lean columns are 0-based, MSBuild's are 1-based.
- **Errors:** they are reported in canonical `file(l,c,l,c): error LVxxxx:` format, which becomes a real, clickable build error. The incremental stamp is written only on success.
- **Packaging:** two packages. The main `LeanVerify` package holds the analyzer, build targets, task and tool binary. `LeanVerify.Tool` ships the same binary as a `dotnet tool`, because a tool package can't be a `PackageReference` (NU1212).
- **Lean toolchain:** can't be bundled (about 560 MiB per platform against nuget.org's roughly 250 MB cap). The package pins a `lean-toolchain` file and elan fetches that version automatically. `lake` is located via the override, then `ELAN_HOME`, then `~/.elan`, then `PATH`. If elan is missing, the build fails with an error giving the install command, and an opt-in setup step installs it. In CI, cache `~/.elan` or use `lean-action`.
- **Still open:** how Lake handles incremental rebuilds of regenerated files, and races when several projects trigger the first toolchain install at once.
