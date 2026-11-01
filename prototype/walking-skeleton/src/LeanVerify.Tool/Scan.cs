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
    public static CSharpCompilation Compile(string srcDir, string refDir, string? specFile = null, bool? checkOverride = null)
    {
        var symbols = new[] { "NET", "NETCOREAPP", "NET5_0_OR_GREATER", "NET6_0_OR_GREATER", "NET7_0_OR_GREATER", "NET8_0_OR_GREATER",
            "NETCOREAPP2_1_OR_GREATER", "NETCOREAPP3_0_OR_GREATER", "NETCOREAPP3_1_OR_GREATER", "NETSTANDARD2_1_OR_GREATER", "RELEASE",
            "NET9_0_OR_GREATER", "NET10_0_OR_GREATER", "NET10_0" };
        var parse = new CSharpParseOptions(LanguageVersion.Preview, documentationMode: DocumentationMode.Parse, preprocessorSymbols: symbols);
        var files = Directory.EnumerateFiles(srcDir, "*.cs", SearchOption.AllDirectories)
            .Where(f => !f.Contains("/obj/") && !f.Contains("/bin/")).ToList();
        if (specFile is not null) files.Add(Path.GetFullPath(specFile));
        var trees = files.Select(f => CSharpSyntaxTree.ParseText(File.ReadAllText(f), parse, f)).ToList();
        // Wrongly adding usings is harmless, so an undeterminable setting counts as on.
        var implicitUsings = EffectiveProperty(srcDir, "ImplicitUsings");
        if (implicitUsings.Ambiguous || implicitUsings.Value?.ToLowerInvariant() is "enable" or "true")
        {
            // What the SDK generates for <ImplicitUsings>enable</ImplicitUsings> (Microsoft.NET.Sdk).
            Console.WriteLine("leanverify: adding the SDK's implicit global usings (from the repo's build files)");
            trees.Add(CSharpSyntaxTree.ParseText(string.Join("\n", new[] { "System", "System.Collections.Generic", "System.IO", "System.Linq",
                "System.Net.Http", "System.Threading", "System.Threading.Tasks" }.Select(n => $"global using global::{n};")), parse, "ImplicitUsings.g.cs"));
        }
        var refs = Directory.EnumerateFiles(refDir, "*.dll").Select(f => MetadataReference.CreateFromFile(f));
        var isChecked = checkOverride ?? DetectChecked(srcDir);
        Console.WriteLine($"leanverify: compiling {srcDir} with checked arithmetic {(isChecked ? "ON" : "off")} ({(checkOverride is null ? "from the repo's build files" : "from --checked")})");
        return CSharpCompilation.Create("corpus", trees, refs,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, checkOverflow: isChecked,
                nullableContextOptions: NullableContextOptions.Enable));
    }

    /// <summary>Faithfulness depends on compiler options, so a <c>CheckForOverflowUnderflow</c> we can't determine
    /// statically is an error unless overridden (the build-integrated mode reads csc's actual arguments instead).</summary>
    static bool DetectChecked(string srcDir)
    {
        var (value, ambiguous) = EffectiveProperty(srcDir, "CheckForOverflowUnderflow");
        if (ambiguous)
        {
            Console.Error.WriteLine($"{srcDir}: error LV9005: can't determine CheckForOverflowUnderflow from the build files (it is conditional or computed). Pass --checked true or --checked false.");
            Environment.Exit(1);
        }
        return string.Equals(value, "true", StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>An MSBuild property's value after evaluating, in order, the nearest Directory.Build.props, the project
    /// file and the nearest Directory.Build.targets: the last definition wins, comments don't count, and a parent
    /// Directory.Build.* counts only if imported. A conditional or computed definition makes it ambiguous until a later
    /// unconditional one replaces it. Other imports aren't followed.</summary>
    static (string? Value, bool Ambiguous) EffectiveProperty(string srcDir, string property)
    {
        var projects = Directory.EnumerateFiles(srcDir, "*.csproj").OrderBy(f => f, StringComparer.Ordinal).Select(f => (string?)f).DefaultIfEmpty(null);
        var results = projects.Select(project =>
        {
            var e = (Value: (string?)null, Ambiguous: false);
            foreach (var file in new[] { FileAbove(srcDir, "Directory.Build.props"), project, FileAbove(srcDir, "Directory.Build.targets") })
                if (file is not null) Evaluate(file, property, ref e);
            return e;
        }).Distinct().ToList();
        return results.Count == 1 ? results[0] : (null, true);
    }

    static string? FileAbove(string? dir, string name)
    {
        for (var d = dir is null ? null : new DirectoryInfo(dir); d is not null; d = d.Parent)
            if (File.Exists(Path.Combine(d.FullName, name))) return Path.Combine(d.FullName, name);
        return null;
    }

    static void Evaluate(string file, string property, ref (string? Value, bool Ambiguous) e)
    {
        System.Xml.Linq.XDocument doc;
        try { doc = System.Xml.Linq.XDocument.Load(file); }
        catch (System.Xml.XmlException) { e.Ambiguous = true; return; }
        foreach (var element in doc.Root!.Elements())
        {
            if (element.Name.LocalName == "Import" && element.Attribute("Project")?.Value is { } import)
            {
                // The usual chain: <Import Project="$([MSBuild]::GetPathOfFileAbove('Directory.Build.props', '$(MSBuildThisFileDirectory)../'))" />
                var name = new[] { "Directory.Build.props", "Directory.Build.targets" }.FirstOrDefault(import.Contains);
                if (name is not null && FileAbove(Path.GetDirectoryName(Path.GetDirectoryName(Path.GetFullPath(file))), name) is { } parent)
                    Evaluate(parent, property, ref e);
            }
            else if (element.Name.LocalName == "PropertyGroup")
                foreach (var definition in element.Elements().Where(x => x.Name.LocalName == property))
                {
                    var value = definition.Value.Trim();
                    if (element.Attribute("Condition") is not null || definition.Attribute("Condition") is not null || value.Contains("$("))
                        e.Ambiguous = true;
                    else
                        e = (value, false);
                }
        }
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

    public static int Run(string srcDir, string outJson, string refDir, bool? checkOverride = null)
    {
        var comp = Compile(srcDir, refDir, checkOverride: checkOverride);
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
