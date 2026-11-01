// PROTOTYPE (walking skeleton) — leanverify: rebuild the C# Compilation from the csc command line,
// translate [LeanVerify] methods to Lean, run `lake build`, map failures back to C# as canonical
// MSBuild diagnostics (file(line,col,endLine,endCol): error LVxxxx: message).
using System.Diagnostics;
using System.Text.Json;
using System.Text.RegularExpressions;
using LeanVerify.Tool;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

var opts = ParseArgs(args);
bool? CheckOverride() => opts.TryGetValue("--checked", out var c) ? bool.Parse(c) : null;

if (opts.TryGetValue("--scan", out var scanDir))
    return LeanVerify.Tool.Scan.Run(scanDir, opts["--out"], opts["--refs"], CheckOverride());
var outDir = Path.GetFullPath(opts["--out"]);
var toolchain = opts.GetValueOrDefault("--toolchain", "leanprover/lean4:v4.35.0");
var sw = Stopwatch.StartNew();
Translation translation;

if (opts.TryGetValue("--hunt", out var huntDir))
{
    // Hunt mode: every in-subset method of a source tree, zero annotations; obligations are "never throws
    // unexpectedly" (and, with --strict, "never silently overflows").
    var compilationH = LeanVerify.Tool.Scan.Compile(huntDir, opts["--refs"], opts.GetValueOrDefault("--spec"), CheckOverride());
    // Caller context: only public entry points are checked; internal helpers are unfolded into them, so a
    // helper's fault counts only when a public path reaches it.
    var publicOnly = opts.GetValueOrDefault("--entry", "public") == "public";
    var strict = opts.ContainsKey("--strict");
    var candidates = LeanVerify.Tool.Scan.Methods(compilationH)
        .Where(m => !publicOnly || (m.DeclaredAccessibility == Accessibility.Public && IsPubliclyVisible(m.ContainingType)))
        .Where(m => m.ContainingNamespace?.ToDisplayString() != "LeanVerify.Spec")
        .Where(m => new Translator(compilationH) { StrictOverflow = strict }.Probe(m).Blocker is null)
        .Where(m => !opts.TryGetValue("--filter", out var flt) || (m.ContainingType.ToDisplayString() + "." + m.Name).Contains(flt))
        .ToList();
    // Translate together; drop any method that breaks the combined translation.
    while (true)
    {
        var hb = int.Parse(opts.GetValueOrDefault("--heartbeats", "200000"));
        try { translation = new Translator(compilationH) { StrictOverflow = strict, Heartbeats = hb }.Translate(candidates); break; }
        catch (TranslationException ex)
        {
            var bad = candidates.FirstOrDefault(c => c.Locations.Any(l => l.SourceTree == ex.Location.SourceTree && l.SourceSpan.IntersectsWith(ex.Location.SourceSpan)))
                ?? candidates[^1];
            Console.WriteLine($"leanverify: hunt: dropping {bad.Name}: {ex.Message}");
            candidates.Remove(bad);
            if (candidates.Count == 0) return 0;
        }
    }
    Console.WriteLine($"leanverify: hunt: {candidates.Count} methods, {translation.Obligations.Count} obligations{(strict ? " (strict overflow)" : "")}");
}
else
{
var rspPath = opts["--rsp"];
var projectDir = Path.GetFullPath(opts["--project-dir"]);

// 1. Rebuild the Compilation exactly as csc saw it.
var cscArgs = File.ReadAllLines(rspPath).Where(l => l.Length > 0).ToArray();
var parsed = CSharpCommandLineParser.Default.Parse(cscArgs, projectDir, sdkDirectory: null);
if (parsed.Errors.Any(e => e.Severity == DiagnosticSeverity.Error))
    return Fail("LV9000", $"could not parse the csc command line: {parsed.Errors.First()}");
var trees = parsed.SourceFiles.Select(f =>
    CSharpSyntaxTree.ParseText(File.ReadAllText(f.Path), parsed.ParseOptions, f.Path)).ToList();
var refs = parsed.MetadataReferences.Select(r => MetadataReference.CreateFromFile(r.Reference));
var compilation = CSharpCompilation.Create(parsed.CompilationName, trees, refs, parsed.CompilationOptions);
var compileErrors = compilation.GetDiagnostics().Where(d => d.Severity == DiagnosticSeverity.Error).ToList();
if (compileErrors.Count > 0)
    return Fail("LV9001", $"rebuilt compilation has {compileErrors.Count} error(s), first: {compileErrors[0]}");

// 2. Translate.
var verified = Translator.FindVerifiedMethods(compilation).ToList();
if (verified.Count == 0)
{
    Console.WriteLine("leanverify: no [LeanVerify] methods found");
    return 0;
}
try
{
    translation = new Translator(compilation).Translate(verified);
}
catch (TranslationException ex)
{
    Report(ex.Location, "LV0002", $"Not in the verifiable subset: {ex.Message}");
    return 1;
}
}

// 3. Write a Lake project into obj/.
Directory.CreateDirectory(outDir);
File.WriteAllText(Path.Combine(outDir, "lean-toolchain"), toolchain + "\n");
File.WriteAllText(Path.Combine(outDir, "lakefile.toml"),
    "name = \"generated\"\ndefaultTargets = [\"Generated\"]\n\n[[lean_lib]]\nname = \"LeanVerify\"\nroots = [\"LeanVerify.Decimal\", \"LeanVerify.DecimalLemmas\"]\n\n[[lean_lib]]\nname = \"Generated\"\nroots = [\"Prelude\", \"Defs\", \"Generated\"]\n");
// The trusted, hand-written Lean (prelude + decimal model + proven lemmas) ships with the tool.
var leanSrc = Path.Combine(AppContext.BaseDirectory, "lean");
foreach (var f in Directory.EnumerateFiles(leanSrc, "*.lean", SearchOption.AllDirectories))
{
    var dest = Path.Combine(outDir, Path.GetRelativePath(leanSrc, f));
    Directory.CreateDirectory(Path.GetDirectoryName(dest)!);
    File.Copy(f, dest, overwrite: true);
}
var leanFile = Path.Combine(outDir, "Generated.lean");
File.WriteAllText(leanFile, translation.LeanSource);
File.WriteAllText(Path.Combine(outDir, "Defs.lean"), translation.DefsSource);
File.WriteAllText(Path.Combine(outDir, "sourcemap.json"), JsonSerializer.Serialize(new
{
    obligations = translation.Obligations.Select(o => new
    {
        o.LeanName, kind = o.Kind.ToString(), o.Description, leanLines = new[] { o.LeanStartLine, o.LeanEndLine }, csharp = Describe(o.CSharpLocation),
    }),
    defs = translation.Defs.Select(d => new
    {
        d.LeanName, leanLines = new[] { d.LeanStartLine, d.LeanEndLine }, csharp = Describe(d.CSharpLocation),
    }),
}, new JsonSerializerOptions { WriteIndented = true }));

// 4. lake build.
var lake = Environment.GetEnvironmentVariable("LEANVERIFY_LAKE")
    ?? new[] { Environment.GetEnvironmentVariable("ELAN_HOME"), Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".elan") }
        .Where(h => h is not null).Select(h => Path.Combine(h!, "bin", "lake")).FirstOrDefault(File.Exists)
    ?? "lake";
var psi = new ProcessStartInfo(lake, "build") { WorkingDirectory = outDir, RedirectStandardOutput = true, RedirectStandardError = true };
Process proc;
try { proc = Process.Start(psi)!; }
catch (Exception ex)
{
    return Fail("LV9002", $"could not start '{lake}' ({ex.Message}). Install elan: https://lean-lang.org/install — or set LEANVERIFY_LAKE");
}
var stdoutTask = proc.StandardOutput.ReadToEndAsync();
var stderrTask = proc.StandardError.ReadToEndAsync();
proc.WaitForExit();
var lakeOutput = await stdoutTask + await stderrTask;
var logPath = Path.Combine(outDir, "lake.log");
File.WriteAllText(logPath, lakeOutput);

// 5. Map Lean errors back to C#.
var errors = ParseLeanErrors(lakeOutput).ToList();
var failed = new HashSet<string>();
var pending = new List<(Obligation Ob, string Code, string Text, string Message, Dictionary<string, string>? Model)>();
foreach (var e in errors)
{
    var ob = translation.Obligations.FirstOrDefault(o => e.Line >= o.LeanStartLine && e.Line <= o.LeanEndLine);
    if (ob is not null)
    {
        if (!failed.Add(ob.LeanName)) continue; // one diagnostic per obligation
        var (code, text) = ob.Kind switch
        {
            ObligationKind.Ensures => ("LV0001", $"{ob.Description} could not be proven"),
            ObligationKind.Safety when ob.Description.StartsWith("may construct an invalid") => ("LV0008", $"Could not prove the type invariant is kept: {ob.Description}"),
            ObligationKind.Safety => ("LV0006", $"Could not prove this never throws: {ob.Description}"),
            _ => ("LV0007", ob.Description),
        };
        pending.Add((ob, code, text, Summarise(e.Message), Model(e.Detail, ob.Parameters)));
        continue;
    }
    var def = translation.Defs.FirstOrDefault(d => e.Line >= d.LeanStartLine && e.Line <= d.LeanEndLine);
    if (def is not null && e.Line >= def.TerminationStartLine)
    {
        if (!failed.Add(def.LeanName + ".termination")) continue;
        Report(def.DecreasesLocation ?? def.CSharpLocation, "LV0005", $"Could not prove '{def.LeanName.Split('.').Last()}' terminates: {Summarise(e.Message)}");
    }
    else if (def is not null)
        Report(def.CSharpLocation, "LV0003", $"Generated Lean for '{def.LeanName}' does not elaborate (translator bug): {Summarise(e.Message)}");
    else
        Console.WriteLine($"{leanFile}({e.Line},{e.Column + 1}): error LV0004: unmapped Lean error: {Summarise(e.Message)}");
}

// Confirm candidate counterexamples by *running* the generated Lean (the faithful model) on them.
var confirmed = ConfirmCounterexamples(pending.Select(p => (p.Ob, p.Model)).ToList(), outDir, lake);
// Where the prover gave no usable model, search boundary values (type extremes, constants from the code
// and contracts ± one step, rounding midpoints), again by running the model. Detection never depends on this.
var searched = SearchCounterexamples(pending.Select((p, i) => confirmed[i] ? null : p.Ob).ToList(), outDir, lake);
for (var i = 0; i < pending.Count; i++)
{
    var (ob, code, text, message, model) = pending[i];
    if (ob.Documented)
    {
        // Documented with <exception cref=...>: the method promises to throw here, so this is intended behaviour.
        var sp = ob.CSharpLocation.GetLineSpan();
        Console.WriteLine($"{sp.Path}({sp.StartLinePosition.Line + 1},{sp.StartLinePosition.Character + 1}): info LV0010: documented exception (intended): {ob.Description}");
        continue;
    }
    if (confirmed[i] && model is not null)
        Report(ob.CSharpLocation, code, $"{text}. Counterexample (confirmed by running the model): {ShowModel(model, ob.Parameters)} [Lean: {ob.LeanName}]");
    else if (searched[i] is { } found)
        Report(ob.CSharpLocation, code, $"{text}. Counterexample (found by boundary search, confirmed by running the model): {found} [Lean: {ob.LeanName}]");
    else
        Report(ob.CSharpLocation, code, $"{text}: {message} [Lean: {ob.LeanName}]");
}
if (proc.ExitCode != 0 && errors.Count == 0)
    return Fail("LV9003", $"lake build failed without a Lean error (see {logPath})");

var proven = translation.Obligations.Count - failed.Count(f => !f.EndsWith(".termination"));
Console.WriteLine($"leanverify: {translation.VerifiedMethodCount} verified method(s), {proven}/{translation.Obligations.Count} obligation(s) proven in {sw.Elapsed.TotalSeconds:F1}s (Lean project: {outDir})");
return failed.Count == 0 && proc.ExitCode == 0 ? 0 : 1;

// ---- helpers ------------------------------------------------------------------------------------

static bool IsPubliclyVisible(INamedTypeSymbol? t)
{
    for (; t is not null; t = t.ContainingType)
        if (t.DeclaredAccessibility != Accessibility.Public) return false;
    return true;
}

static Dictionary<string, string> ParseArgs(string[] a)
{
    var d = new Dictionary<string, string>();
    for (var i = 0; i + 1 < a.Length; i += 2) d[a[i]] = a[i + 1];
    return d;
}

static void Report(Location loc, string code, string message)
{
    var span = loc.GetLineSpan();
    if (!span.IsValid) { Console.WriteLine($"leanverify: error {code}: {message}"); return; }
    // MSBuild canonical format; Roslyn lines/cols are 0-based, MSBuild's are 1-based.
    Console.WriteLine($"{span.Path}({span.StartLinePosition.Line + 1},{span.StartLinePosition.Character + 1},{span.EndLinePosition.Line + 1},{span.EndLinePosition.Character + 1}): error {code}: {message}");
}

static int Fail(string code, string message)
{
    Console.WriteLine($"leanverify: error {code}: {message}");
    return 1;
}

static object Describe(Location loc)
{
    var s = loc.GetLineSpan();
    return new { file = s.Path, line = s.StartLinePosition.Line + 1, column = s.StartLinePosition.Character + 1 };
}

static string Summarise(string message)
{
    var first = message.Split('\n')[0].Trim();
    return first.Length > 200 ? first[..200] + "…" : first;
}

static IEnumerable<(int Line, int Column, string Message, string Detail)> ParseLeanErrors(string output)
{
    // Lake prints e.g. "error: Generated.lean:12:2: `grind` failed" followed by indented detail lines.
    var rx = new Regex(@"^error: (?<file>[^\s:]+\.lean):(?<line>\d+):(?<col>\d+): (?<msg>.*)$");
    var lines = output.Split('\n');
    for (var i = 0; i < lines.Length; i++)
    {
        var m = rx.Match(lines[i].TrimEnd('\r'));
        if (!m.Success) continue;
        if (Path.GetFileName(m.Groups["file"].Value) == "Defs.lean") continue; // executable copy; errors duplicate Generated.lean
        if (Path.GetFileName(m.Groups["file"].Value) != "Generated.lean")
        {
            // An error in the shipped prelude is a tool bug, never a property of the user's code.
            Console.WriteLine($"leanverify: error LV9004: the LeanVerify prelude failed to build: {m.Groups["file"].Value}:{m.Groups["line"].Value}: {m.Groups["msg"].Value}");
            continue;
        }
        var end = i + 1;
        while (end < lines.Length && !lines[end].StartsWith("error:") && !lines[end].StartsWith("warning:")) end++;
        yield return (int.Parse(m.Groups["line"].Value), int.Parse(m.Groups["col"].Value), m.Groups["msg"].Value,
            string.Join("\n", lines[i..end]));
    }
}

// grind's failure report includes "[cutsat] Assignment satisfying linear constraints": a model of the
// negated goal. Read parameter values from it (ints via `.toInt`, decimals via `.units`); parameters it
// leaves unconstrained default to zero. The model can be spurious, so it is confirmed by execution below.
static Dictionary<string, string>? Model(string detail, IReadOnlyList<(string Name, ITypeSymbol Type)> parameters)
{
    if (parameters.Count == 0 || !detail.Contains("[cutsat] Assignment")) return null;
    if (parameters.Any(p => p.Type.SpecialType is not (SpecialType.System_Int32 or SpecialType.System_Decimal))) return null;
    var values = new Dictionary<string, string>();
    foreach (Match m in Regex.Matches(detail, @"\[assign\] (?<name>[A-Za-z_][A-Za-z0-9_]*)(?<sfx>\.toInt|\.toNat|\.units)? := (?<v>-?\d+)\s*$", RegexOptions.Multiline))
    {
        var name = m.Groups["name"].Value;
        var p = parameters.FirstOrDefault(x => x.Name == name);
        if (p.Type is null) continue;
        var sfx = m.Groups["sfx"].Value;
        if (p.Type.SpecialType == SpecialType.System_Decimal ? sfx == ".units" : sfx == ".toInt" || (sfx == "" && !values.ContainsKey(name)))
            values[name] = m.Groups["v"].Value;
    }
    if (values.Count == 0) return null;
    foreach (var p in parameters) values.TryAdd(p.Name, "0");
    return values;
}

static string ShowModel(Dictionary<string, string> model, IReadOnlyList<(string Name, ITypeSymbol Type)> parameters) =>
    string.Join(", ", parameters.Select(p => $"{p.Name} = {(p.Type.SpecialType == SpecialType.System_Decimal ? DecimalText(model[p.Name]) : Pretty(model[p.Name], p.Type))}"));

/// <summary>Units of 10^-28 → C# decimal literal text (smallest scale that represents it).</summary>
static string DecimalText(string units)
{
    var v = System.Numerics.BigInteger.Parse(units);
    var neg = v.Sign < 0;
    var a = System.Numerics.BigInteger.Abs(v);
    var whole = a / System.Numerics.BigInteger.Pow(10, 28);
    var frac = (a % System.Numerics.BigInteger.Pow(10, 28)).ToString().PadLeft(28, '0').TrimEnd('0');
    return (neg ? "-" : "") + whole + (frac.Length > 0 ? "." + frac : "") + "m";
}

/// <summary>Lean term for a model value: `(n : Int32)` or `(Dec.lit neg mant scale)` at the smallest exact scale.</summary>
static string? LeanArg(string value, ITypeSymbol type)
{
    var v = System.Numerics.BigInteger.Parse(value);
    if (type.SpecialType == SpecialType.System_Int32)
        return v < int.MinValue || v > int.MaxValue ? null : $"({v} : Int32)";
    var a = System.Numerics.BigInteger.Abs(v);
    for (var s = 0; s <= 28; s++)
    {
        var p = System.Numerics.BigInteger.Pow(10, 28 - s);
        if (a % p != 0) continue;
        var mant = a / p;
        return mant >= System.Numerics.BigInteger.Pow(2, 96) ? null : $"(Dec.lit {(v.Sign < 0 ? "true" : "false")} {mant} {s})";
    }
    return null;
}

static List<(string Lean, string Show)> Candidates(ITypeSymbol type, IReadOnlyList<decimal> seeds)
{
    var list = new List<decimal>();
    if (type.SpecialType == SpecialType.System_Int32)
    {
        list.AddRange([0, 1, -1, 2, -2, int.MinValue, int.MinValue + 1, int.MaxValue, int.MaxValue - 1, 1 << 30, -(1 << 30), (1 << 30) + 1, 46341, 65536]);
        foreach (var s in seeds.Where(s => s == decimal.Truncate(s)))
            list.AddRange([s, s - 1, s + 1, -s, s / 2 == decimal.Truncate(s / 2) ? s / 2 : s]);
        return list.Where(v => v >= int.MinValue && v <= int.MaxValue).Distinct()
            .Select(v => ($"({(int)v} : Int32)", v == int.MinValue ? "int.MinValue" : v == int.MaxValue ? "int.MaxValue" : ((int)v).ToString())).ToList();
    }
    list.AddRange([0m, 1m, -1m, 0.5m, 0.01m, 0.005m, 0.015m, 0.025m, 0.125m, 2.345m, 2.355m, 1.005m, 3m, 10m, 100m,
        decimal.MaxValue, decimal.MinValue, 0.0000000000000000000000000001m]);
    foreach (var s in seeds)
        foreach (var d in new[] { s, s - 0.01m, s + 0.01m, s - 0.005m, s + 0.005m, -s, s + 0.0000000000000000000000000001m })
            list.Add(d);
    return list.Distinct().Select(v => (Translator.DecLiteral(v), v.ToString(System.Globalization.CultureInfo.InvariantCulture) + "m")).ToList();
}

static string?[] SearchCounterexamples(List<Obligation?> items, string outDir, string lake)
{
    var result = new string?[items.Count];
    var sb = new System.Text.StringBuilder("import Defs\nopen LeanVerify\n");
    var jobs = new List<(int Index, List<List<(string Lean, string Show)>> Cands)>();
    for (var i = 0; i < items.Count; i++)
    {
        var ob = items[i];
        if (ob?.CheckTemplate is null || ob.Parameters.Count is 0 or > 3) continue;
        if (ob.Parameters.Any(p => p.Type.SpecialType is not (SpecialType.System_Int32 or SpecialType.System_Decimal))) continue;
        var cands = ob.Parameters.Select(p => Candidates(p.Type, ob.Seeds)).ToList();
        var k = jobs.Count;
        for (var j = 0; j < cands.Count; j++)
        {
            var t = ob.Parameters[j].Type.SpecialType == SpecialType.System_Int32 ? "Int32" : "Dec";
            sb.AppendLine($"def cand{k}_{j} : Array {t} := #[{string.Join(", ", cands[j].Select(c => c.Lean))}]");
        }
        var loops = string.Concat(Enumerable.Range(0, cands.Count).Select(j => $"{new string(' ', 2 + 2 * j)}for i{j} in [0:cand{k}_{j}.size] do\n"));
        var lets = string.Join("; ", Enumerable.Range(0, cands.Count).Select(j => $"let x{j} := cand{k}_{j}[i{j}]!"));
        var ind = new string(' ', 2 + 2 * cands.Count);
        var check = ob.CheckTemplate.Replace("{ARGS}", string.Join(" ", Enumerable.Range(0, cands.Count).Select(j => $"x{j}")));
        var idx = string.Join(",", Enumerable.Range(0, cands.Count).Select(j => $"{{i{j}}}"));
        sb.AppendLine($"#eval Id.run do\n{loops}{ind}{lets}\n{ind}if {check} then return s!\"found {k}:{idx}\"\n  return \"none {k}\"");
        jobs.Add((i, cands));
    }
    if (jobs.Count == 0) return result;
    File.WriteAllText(Path.Combine(outDir, "Search.lean"), sb.ToString());
    var psi = new ProcessStartInfo(lake, "env lean Search.lean") { WorkingDirectory = outDir, RedirectStandardOutput = true, RedirectStandardError = true };
    using var proc = Process.Start(psi)!;
    var output = proc.StandardOutput.ReadToEnd() + proc.StandardError.ReadToEnd();
    proc.WaitForExit();
    foreach (Match m in Regex.Matches(output, "found (?<k>\\d+):(?<idx>[\\d,]+)"))
    {
        var (index, cands) = jobs[int.Parse(m.Groups["k"].Value)];
        var ids = m.Groups["idx"].Value.Split(',').Select(int.Parse).ToList();
        var ob = items[index]!;
        result[index] = string.Join(", ", ob.Parameters.Select((p, j) => $"{p.Name} = {cands[j][ids[j]].Show}"));
    }
    return result;
}

static bool[] ConfirmCounterexamples(List<(Obligation Ob, Dictionary<string, string>? Model)> items, string outDir, string lake)
{
    var result = new bool[items.Count];
    var checks = new List<(int Index, string Term)>();
    for (var i = 0; i < items.Count; i++)
    {
        var (ob, model) = items[i];
        if (model is null || ob.CheckTemplate is null) continue;
        var args = ob.Parameters.Select(p => LeanArg(model[p.Name], p.Type)).ToList();
        if (args.Any(a => a is null)) continue;
        checks.Add((i, ob.CheckTemplate.Replace("{ARGS}", string.Join(" ", args))));
    }
    if (checks.Count == 0) return result;
    var file = Path.Combine(outDir, "Check.lean");
    File.WriteAllText(file, "import Defs\nopen LeanVerify\n" + string.Join("\n", checks.Select(c => $"#eval {c.Term}")) + "\n");
    var psi = new ProcessStartInfo(lake, "env lean Check.lean") { WorkingDirectory = outDir, RedirectStandardOutput = true, RedirectStandardError = true };
    using var proc = Process.Start(psi)!;
    var output = proc.StandardOutput.ReadToEnd() + proc.StandardError.ReadToEnd();
    proc.WaitForExit();
    var answers = output.Split('\n').Select(l => l.Trim()).Where(l => l is "true" or "false").ToList();
    if (answers.Count != checks.Count) return result; // couldn't run the checks: show no counterexamples rather than unconfirmed ones
    for (var k = 0; k < checks.Count; k++) result[checks[k].Index] = answers[k] == "true";
    return result;
}

static string Pretty(string v, ITypeSymbol t) => (t.SpecialType, v) switch
{
    (SpecialType.System_Int32, "2147483647") => "int.MaxValue",
    (SpecialType.System_Int32, "-2147483648") => "int.MinValue",
    _ => v,
};
