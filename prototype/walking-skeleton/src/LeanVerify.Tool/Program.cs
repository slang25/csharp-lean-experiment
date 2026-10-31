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
var rspPath = opts["--rsp"];
var projectDir = Path.GetFullPath(opts["--project-dir"]);
var outDir = Path.GetFullPath(opts["--out"]);
var toolchain = opts.GetValueOrDefault("--toolchain", "leanprover/lean4:v4.35.0");
var sw = Stopwatch.StartNew();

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
Translation translation;
try
{
    translation = new Translator(compilation).Translate(verified);
}
catch (TranslationException ex)
{
    Report(ex.Location, "LV0002", $"Not in the verifiable subset: {ex.Message}");
    return 1;
}

// 3. Write a Lake project into obj/.
Directory.CreateDirectory(outDir);
File.WriteAllText(Path.Combine(outDir, "lean-toolchain"), toolchain + "\n");
File.WriteAllText(Path.Combine(outDir, "lakefile.toml"),
    "name = \"generated\"\ndefaultTargets = [\"Generated\"]\n\n[[lean_lib]]\nname = \"Generated\"\nroots = [\"Prelude\", \"Generated\"]\n");
File.Copy(Path.Combine(AppContext.BaseDirectory, "Prelude.lean"), Path.Combine(outDir, "Prelude.lean"), overwrite: true);
var leanFile = Path.Combine(outDir, "Generated.lean");
File.WriteAllText(leanFile, translation.LeanSource);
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
foreach (var e in errors)
{
    var ob = translation.Obligations.FirstOrDefault(o => e.Line >= o.LeanStartLine && e.Line <= o.LeanEndLine);
    if (ob is not null)
    {
        if (!failed.Add(ob.LeanName)) continue; // one diagnostic per obligation
        var (code, text) = ob.Kind switch
        {
            ObligationKind.Ensures => ("LV0001", $"{ob.Description} could not be proven"),
            ObligationKind.Safety => ("LV0006", $"Could not prove this never throws: {ob.Description}"),
            _ => ("LV0007", ob.Description),
        };
        var cex = Counterexample(e.Detail, ob.Parameters);
        Report(ob.CSharpLocation, code, cex is null
            ? $"{text}: {Summarise(e.Message)} [Lean: {ob.LeanName}]"
            : $"{text}. Possible counterexample: {cex} [Lean: {ob.LeanName}]");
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
if (proc.ExitCode != 0 && errors.Count == 0)
    return Fail("LV9003", $"lake build failed without a Lean error (see {logPath})");

var proven = translation.Obligations.Count - failed.Count(f => !f.EndsWith(".termination"));
Console.WriteLine($"leanverify: {translation.VerifiedMethodCount} verified method(s), {proven}/{translation.Obligations.Count} obligation(s) proven in {sw.Elapsed.TotalSeconds:F1}s (Lean project: {outDir})");
return failed.Count == 0 && proc.ExitCode == 0 ? 0 : 1;

// ---- helpers ------------------------------------------------------------------------------------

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
        var end = i + 1;
        while (end < lines.Length && !lines[end].StartsWith("error:") && !lines[end].StartsWith("warning:")) end++;
        yield return (int.Parse(m.Groups["line"].Value), int.Parse(m.Groups["col"].Value), m.Groups["msg"].Value,
            string.Join("\n", lines[i..end]));
    }
}

// grind's failure report includes "[cutsat] Assignment satisfying linear constraints": a model of the
// negated goal. When it pins every parameter, that's a counterexample we can show in C# terms.
static string? Counterexample(string detail, IReadOnlyList<(string Name, ITypeSymbol Type)> parameters)
{
    if (parameters.Count == 0 || !detail.Contains("[cutsat] Assignment")) return null;
    var values = new Dictionary<string, string>();
    foreach (Match m in Regex.Matches(detail, @"\[assign\] (?<name>[A-Za-z_][A-Za-z0-9_]*)(?<sfx>\.toInt|\.toNat)? := (?<v>-?\d+)\s*$", RegexOptions.Multiline))
    {
        var name = m.Groups["name"].Value;
        var signed = parameters.FirstOrDefault(p => p.Name == name).Type?.SpecialType is SpecialType.System_Int32 or SpecialType.System_Int64;
        // For signed C# types prefer the .toInt view (the raw BitVec value is unsigned).
        if (m.Groups["sfx"].Value == ".toInt" || !values.ContainsKey(name) && !(signed && m.Groups["sfx"].Value == ""))
            values[name] = m.Groups["v"].Value;
        else if (!values.ContainsKey(name)) values[name] = m.Groups["v"].Value;
    }
    var shown = parameters.Where(p => values.ContainsKey(p.Name)).ToList();
    if (shown.Count == 0) return null;
    var text = string.Join(", ", shown.Select(p => $"{p.Name} = {Pretty(values[p.Name], p.Type)}"));
    return shown.Count < parameters.Count ? text + " (other parameters unconstrained)" : text;
}

static string Pretty(string v, ITypeSymbol t) => (t.SpecialType, v) switch
{
    (SpecialType.System_Int32, "2147483647") => "int.MaxValue",
    (SpecialType.System_Int32, "-2147483648") => "int.MinValue",
    _ => v,
};
