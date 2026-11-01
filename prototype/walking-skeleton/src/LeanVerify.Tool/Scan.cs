// PROTOTYPE: corpus scan. Builds a Compilation straight from a source tree (no MSBuild, nothing from the
// repo is executed) against the .NET reference assemblies, then probes every method with the translator.
using System.Text.Json;
using System.Text.RegularExpressions;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace LeanVerify.Tool;

static class Scan
{
    public static CSharpCompilation Compile(string srcDir, string refDir, string? specFile = null)
    {
        var symbols = new[] { "NET", "NETCOREAPP", "NET5_0_OR_GREATER", "NET6_0_OR_GREATER", "NET7_0_OR_GREATER", "NET8_0_OR_GREATER",
            "NETCOREAPP2_1_OR_GREATER", "NETCOREAPP3_0_OR_GREATER", "NETCOREAPP3_1_OR_GREATER", "NETSTANDARD2_1_OR_GREATER", "RELEASE",
            "NET9_0_OR_GREATER", "NET10_0_OR_GREATER", "NET10_0" };
        var parse = new CSharpParseOptions(LanguageVersion.Preview, documentationMode: DocumentationMode.Parse, preprocessorSymbols: symbols);
        var files = Directory.EnumerateFiles(srcDir, "*.cs", SearchOption.AllDirectories)
            .Where(f => !f.Contains("/obj/") && !f.Contains("/bin/")).ToList();
        if (specFile is not null) files.Add(Path.GetFullPath(specFile));
        var trees = files.Select(f => CSharpSyntaxTree.ParseText(File.ReadAllText(f), parse, f)).ToList();
        if (BuildSetting(srcDir, "ImplicitUsings", "enable"))
        {
            // What the SDK generates for <ImplicitUsings>enable</ImplicitUsings> (Microsoft.NET.Sdk).
            Console.WriteLine("leanverify: adding the SDK's implicit global usings (from the repo's build files)");
            trees.Add(CSharpSyntaxTree.ParseText(string.Join("\n", new[] { "System", "System.Collections.Generic", "System.IO", "System.Linq",
                "System.Net.Http", "System.Threading", "System.Threading.Tasks" }.Select(n => $"global using global::{n};")), parse, "ImplicitUsings.g.cs"));
        }
        var refs = Directory.EnumerateFiles(refDir, "*.dll").Select(f => MetadataReference.CreateFromFile(f));
        var isChecked = DetectChecked(srcDir);
        Console.WriteLine($"leanverify: compiling {srcDir} with checked arithmetic {(isChecked ? "ON" : "off")} (from the repo's build files)");
        return CSharpCompilation.Create("corpus", trees, refs,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, checkOverflow: isChecked,
                nullableContextOptions: NullableContextOptions.Enable));
    }

    /// <summary>Faithfulness depends on compiler options: honour <c>CheckForOverflowUnderflow</c> set in the
    /// project file or any Directory.Build.props above it (the real tool reads csc's actual arguments instead).</summary>
    static bool DetectChecked(string srcDir) => BuildSetting(srcDir, "CheckForOverflowUnderflow", "true");

    /// <summary>Is an MSBuild property set to a value in the project file or any Directory.Build.props above it?</summary>
    static bool BuildSetting(string srcDir, string property, string value)
    {
        var files0 = Directory.EnumerateFiles(srcDir, "*.csproj").ToList();
        for (var d = new DirectoryInfo(srcDir); d is not null; d = d.Parent)
            files0.AddRange(d.EnumerateFiles("Directory.Build.props").Select(f => f.FullName));
        return files0.Any(f => System.Text.RegularExpressions.Regex.IsMatch(File.ReadAllText(f),
            $@"<{property}>\s*{value}\s*</{property}>", System.Text.RegularExpressions.RegexOptions.IgnoreCase));
    }

    static bool DetectCheckedOld(string srcDir)
    {
        var files = Directory.EnumerateFiles(srcDir, "*.csproj").ToList();
        for (var d = new DirectoryInfo(srcDir); d is not null; d = d.Parent)
            files.AddRange(d.EnumerateFiles("Directory.Build.props").Select(f => f.FullName));
        return files.Any(f => System.Text.RegularExpressions.Regex.IsMatch(File.ReadAllText(f),
            @"<CheckForOverflowUnderflow>\s*true\s*</CheckForOverflowUnderflow>", System.Text.RegularExpressions.RegexOptions.IgnoreCase));
    }

    /// <summary>Exceptions a method documents with <c>&lt;exception cref="..."&gt;</c> (intended behaviour, not bugs).</summary>
    public static HashSet<string> DocumentedExceptions(IMethodSymbol m)
    {
        var xml = m.GetDocumentationCommentXml() ?? "";
        if (m.AssociatedSymbol is { } a) xml += a.GetDocumentationCommentXml() ?? "";
        return System.Text.RegularExpressions.Regex.Matches(xml, "<exception\\b[^>]*\\bcref=\"T:System\\.(\\w+)\"").Select(x => x.Groups[1].Value).ToHashSet();
    }

    /// <summary>Everything callable with a body: methods, and also operators, conversions and constructors,
    /// which are where a value type's API lives.</summary>
    static IEnumerable<BaseMethodDeclarationSyntax> Declarations(SyntaxTree t) =>
        t.GetRoot().DescendantNodes().OfType<BaseMethodDeclarationSyntax>().Where(d => d is not DestructorDeclarationSyntax);

    public static IEnumerable<IMethodSymbol> Methods(Compilation comp) =>
        comp.SyntaxTrees.SelectMany(t =>
        {
            var model = comp.GetSemanticModel(t);
            return Declarations(t)
                .Where(d => d.Body is not null || d.ExpressionBody is not null)
                .Select(d => model.GetDeclaredSymbol(d)).OfType<IMethodSymbol>();
        });

    public static int Run(string srcDir, string outJson, string refDir)
    {
        var comp = Compile(srcDir, refDir);
        var trees = comp.SyntaxTrees.Where(t => !t.FilePath.EndsWith(".g.cs")).ToList();
        var files = trees.Select(t => t.FilePath).ToList();
        var errors = comp.GetDiagnostics().Count(d => d.Severity == DiagnosticSeverity.Error);

        var results = new List<object>();
        var blockers = new Dictionary<string, int>();
        int total = 0, ok = 0;
        foreach (var tree in trees)
        {
            var model = comp.GetSemanticModel(tree);
            foreach (var decl in Declarations(tree))
            {
                if (decl.Body is null && decl.ExpressionBody is null) continue;
                if (model.GetDeclaredSymbol(decl) is not IMethodSymbol m) continue;
                total++;
                var (blocker, at, sites) = new Translator(comp).Probe(m);
                var cat = blocker is null ? "OK" : Categorise(blocker);
                if (blocker is null) ok++;
                blockers[cat] = blockers.GetValueOrDefault(cat) + 1;
                results.Add(new
                {
                    method = m.ContainingType.ToDisplayString() + "." + m.Name,
                    file = Path.GetRelativePath(srcDir, tree.FilePath),
                    line = decl.GetLocation().GetLineSpan().StartLinePosition.Line + 1,
                    isStatic = m.IsStatic,
                    category = cat,
                    blocker,
                    faultSites = sites,
                    lines = decl.GetLocation().GetLineSpan().EndLinePosition.Line - decl.GetLocation().GetLineSpan().StartLinePosition.Line + 1,
                });
            }
        }
        File.WriteAllText(outJson, JsonSerializer.Serialize(new { srcDir, files = files.Count, compileErrors = errors, total, ok, blockers = blockers.OrderByDescending(kv => kv.Value), methods = results },
            new JsonSerializerOptions { WriteIndented = true }));
        Console.WriteLine($"scan {srcDir}: {files.Count} files, {errors} compile errors (missing deps are expected), {total} methods, {ok} translatable ({100.0 * ok / Math.Max(1, total):F1}%)");
        foreach (var (k, v) in blockers.OrderByDescending(kv => kv.Value).Take(15)) Console.WriteLine($"  {v,5}  {k}");
        return 0;
    }

    /// <summary>Normalise a blocker message into a category (strip names and code).</summary>
    static string Categorise(string msg)
    {
        if (msg.Contains("must be a non-generic static method")) return "instance or generic method";
        if (msg.Contains("has no source to translate")) return "calls code outside the project (BCL/other)";
        if (msg.StartsWith("Translator crash")) return msg;
        var m = Regex.Match(msg, @"^(Statement|Expression|Operator|Pattern) '(?<k>[A-Za-z]+)'");
        if (m.Success) return $"{m.Groups[1].Value.ToLower()}: {m.Groups["k"].Value}";
        m = Regex.Match(msg, @"^Type '(?<t>[^']+)'");
        if (m.Success) return $"type: {Regex.Replace(m.Groups["t"].Value, @"<.*>", "<…>")}";
        return Regex.Replace(msg, @"'[^']*'", "'…'");
    }
}
