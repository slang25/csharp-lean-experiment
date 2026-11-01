// PROTOTYPE (walking skeleton, phase 2) — throwaway translator.
// Every translated method becomes `def M (params) : Result T := do …` (ADR 0001: shallow, monadic).
// Expressions are flattened into do-notation (A-normal form): anything that can throw gets its own
// `let tN ← …` line with a numbered *site*, and every site becomes a separate proof obligation.
using System.Text;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

namespace LeanVerify.Tool;

sealed class TranslationException(string message, Location location) : Exception(message)
{
    public Location Location { get; } = location;
}

enum ObligationKind { Ensures, Safety, Precondition }

/// <summary>One theorem we ask Lean to prove, and where in C# it came from.</summary>
sealed record Obligation(string LeanName, ObligationKind Kind, string Description, Location CSharpLocation)
{
    public IReadOnlyList<(string Name, ITypeSymbol Type)> Parameters { get; init; } = [];
    /// <summary>A Lean `Bool` term, with `{ARGS}` for the arguments, that is true exactly when the
    /// arguments are a genuine counterexample (precondition holds, and the fault/postcondition failure happens).</summary>
    public string? CheckTemplate { get; init; }
    /// <summary>Numeric literals from the method, its contracts and the predicate: seeds for counterexample search.</summary>
    public IReadOnlyList<decimal> Seeds { get; init; } = [];
    /// <summary>The method (or the helper the fault is in) documents this exception: intended behaviour.</summary>
    public bool Documented { get; init; }
    public int LeanStartLine { get; set; }
    public int LeanEndLine { get; set; }
}

/// <summary>A translated def and the C# method it came from (for mapping elaboration/termination errors).</summary>
sealed record DefSpan(string LeanName, Location CSharpLocation, int LeanStartLine, int LeanEndLine, int TerminationStartLine, Location? DecreasesLocation);

sealed class Translation
{
    public required string LeanSource { get; init; }
    /// <summary>Just the defs (no theorems): always builds, so candidate counterexamples can be executed.</summary>
    public required string DefsSource { get; init; }
    public required List<Obligation> Obligations { get; init; }
    public required List<DefSpan> Defs { get; init; }
    public required int VerifiedMethodCount { get; init; }
}

/// <summary>A place where C# can throw (or a callee precondition must hold).</summary>
sealed record Site(int Id, string FaultKind, string Description, Location Location, IMethodSymbol Owner);

/// <summary>Lines of a do-block under construction.</summary>
sealed class Block
{
    public List<string> Lines { get; } = [];
    public void Add(string line) => Lines.Add(line);
    public bool IsEmpty => Lines.Count == 0;
}

sealed class MethodInfo
{
    public required IMethodSymbol Symbol { get; init; }
    public string? RequiresDef { get; set; }      // full Lean def text for M.requires, if any
    public string Body { get; set; } = "";
    public string? Measure { get; set; }
    public Location? DecreasesLocation { get; set; }
    public bool IsRecursive { get; set; }
    public HashSet<IMethodSymbol> Callees { get; } = new(SymbolEqualityComparer.Default);
    public List<Site> Sites { get; } = [];
    public bool IsCtor { get; set; }
    /// <summary>What falling off the end means: `pure ()` for void, the built structure for constructors.</summary>
    public string? EndTerm { get; set; }
}

sealed partial class Translator(Compilation compilation)
{
    /// <summary>Per-obligation proof budget (Lean's default is 200000).</summary>
    public int Heartbeats { get; init; } = 1000000;

    const string LeanVerifyAttr = "LeanVerify.LeanVerifyAttribute";
    const string EnsuresAttr = "LeanVerify.EnsuresAttribute";
    const string ContractType = "LeanVerify.Contract";

    static readonly HashSet<string> LeanKeywords =
    [
        "def", "theorem", "fun", "let", "if", "then", "else", "match", "with", "do", "end", "have",
        "show", "from", "at", "by", "in", "where", "structure", "class", "instance", "namespace",
        "open", "import", "section", "variable", "example", "abbrev", "return", "for", "unless", "mut",
    ];

    readonly List<MethodInfo> _defOrder = [];
    readonly Dictionary<IMethodSymbol, MethodInfo> _info = new(SymbolEqualityComparer.Default);
    readonly HashSet<IMethodSymbol> _visiting = new(SymbolEqualityComparer.Default);
    readonly List<INamedTypeSymbol> _records = [];
    int _nextSite = 1;
    int _nextTemp = 1;
    MethodInfo _current = null!;

    public static IEnumerable<IMethodSymbol> FindVerifiedMethods(Compilation compilation) =>
        compilation.SyntaxTrees
            .SelectMany(t =>
            {
                var model = compilation.GetSemanticModel(t);
                return t.GetRoot().DescendantNodes().OfType<MethodDeclarationSyntax>()
                    .Select(m => model.GetDeclaredSymbol(m))
                    .OfType<IMethodSymbol>();
            })
            .Where(m => m.GetAttributes().Any(a => a.AttributeClass?.ToDisplayString() == LeanVerifyAttr));

    public Translation Translate(IReadOnlyList<IMethodSymbol> verified)
    {
        var verifiedSet = verified.ToHashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        var ensures = new List<(IMethodSymbol Method, IMethodSymbol Predicate, AttributeData Attr)>();
        foreach (var inv in verified.SelectMany(InvariantsUsedBy).Distinct(SymbolEqualityComparer.Default).Cast<IMethodSymbol>())
            Visit(inv);
        foreach (var m in verified)
        {
            Visit(m);
            foreach (var attr in m.GetAttributes().Where(a => a.AttributeClass?.ToDisplayString() == EnsuresAttr))
            {
                var predName = attr.ConstructorArguments[0].Value as string ?? "";
                var attrLoc = attr.ApplicationSyntaxReference!.GetSyntax().GetLocation();
                var pred = m.ContainingType.GetMembers(predName).OfType<IMethodSymbol>().SingleOrDefault()
                    ?? throw new TranslationException($"Ensures predicate '{predName}' not found on {m.ContainingType.Name}", attrLoc);
                CheckPredicateShape(m, pred, attrLoc);
                Visit(pred);
                ensures.Add((m, pred, attr));
            }
        }

        var sb = new StringBuilder();
        var defs = new List<DefSpan>();
        var obligations = new List<Obligation>();
        int Line() => sb.ToString().Count(c => c == '\n') + 1;

        sb.AppendLine("-- GENERATED by leanverify (walking-skeleton prototype, phase 2). Do not edit.");
        sb.AppendLine("-- Faithful semantics: int → Int32 (wrapping unless `checked`); `/`, `%`, `checked`, switch and");
        sb.AppendLine("-- callee preconditions are fault *sites*, each with its own proof obligation.");
        sb.AppendLine("import Prelude");
        sb.AppendLine("open LeanVerify");
        sb.AppendLine("set_option linter.unusedVariables false");
        sb.AppendLine("set_option linter.unusedSimpArgs false");
        sb.AppendLine("-- Proof budget per obligation (Lean's default is 200000; case-heavy decimal proofs need more).");
        sb.AppendLine($"set_option maxHeartbeats {Heartbeats}");
        sb.AppendLine("-- Elaborate theorems one at a time: parallel grind runs can need many GB between them.");
        sb.AppendLine("set_option Elab.async false");
        sb.AppendLine();

        foreach (var r in _records)
        {
            // @[ext, grind ext]: lets grind prove record equalities field by field (C# record value equality).
            sb.AppendLine($"@[ext, grind ext] structure {TypeName(r)} where");
            foreach (var (fname, ftype) in StructFields(r))
                sb.AppendLine($"  {fname} : {LeanType(ftype, Location.None)}");
            sb.AppendLine("  deriving DecidableEq, Repr, Inhabited");
            sb.AppendLine();
        }

        foreach (var mi in _defOrder)
        {
            var m = mi.Symbol;
            var start = Line();
            if (mi.RequiresDef is not null)
            {
                sb.Append(mi.RequiresDef);
                sb.AppendLine();
            }
            sb.AppendLine($"def {LeanName(m)} {Binders(m)} : Result {ReturnType(m)} := do");
            sb.AppendLine(mi.Body);
            var termStart = int.MaxValue;
            if (mi.IsRecursive)
            {
                termStart = Line();
                if (mi.Measure is not null) sb.AppendLine($"termination_by {mi.Measure}");
                sb.AppendLine("decreasing_by");
                sb.AppendLine("  all_goals (try simp only [" + string.Join(", ", RequiresDefsReachable(mi).Append("pure")) + "] at *)");
                sb.AppendLine("  lv_decreasing");
            }
            defs.Add(new DefSpan(LeanName(m), Loc(m), start, Line() - 1, termStart, mi.DecreasesLocation));
            sb.AppendLine();
        }

        // The executable copy for counterexample checks must build even when a termination proof fails:
        // recursive methods become `partial def` there (runnable, but nothing is proven about them).
        var defsSource = System.Text.RegularExpressions.Regex.Replace(sb.ToString(),
            @"termination_by [^\n]*\n|decreasing_by\n(  [^\n]*\n)*", "");
        foreach (var rec in _defOrder.Where(x => x.IsRecursive))
            defsSource = defsSource.Replace($"def {LeanName(rec.Symbol)} ", $"partial def {LeanName(rec.Symbol)} ");

        // Safety obligations: every fault site in a verified method or in a non-verified helper it reaches.
        foreach (var m in verified)
        {
            var mi = _info[m];
            var sites = Reachable(mi, verifiedSet).SelectMany(x => x.Sites).Where(x => x.FaultKind != "thrown").ToList();
            foreach (var site in sites)
            {
                var name = $"{LeanName(m)}.safe_s{site.Id}_{site.FaultKind}";
                var via = SymbolEqualityComparer.Default.Equals(site.Owner, m) ? "" : $" (reached from '{m.Name}')";
                var kind = site.FaultKind == "precondition" ? ObligationKind.Precondition : ObligationKind.Safety;
                var ob = new Obligation(name, kind, site.Description + via, site.Location)
                {
                    LeanStartLine = Line(), Parameters = Params(m), Seeds = SeedsOf(m),
                    Documented = ExceptionName(site.FaultKind) is { } exn
                                 && (Scan.DocumentedExceptions(m).Contains(exn) || Scan.DocumentedExceptions(site.Owner).Contains(exn)),
                    CheckTemplate = WithPre(mi, $"(match {LeanName(m)} {{ARGS}} with | .error f => decide (f = (⟨.{site.FaultKind}, {site.Id}⟩ : Fault)) | _ => false)"),
                };
                sb.AppendLine($"theorem {name} {Binders(m)}{Hyp(mi)} :");
                sb.AppendLine($"    {Call(m)} ≠ .error ⟨.{site.FaultKind}, {site.Id}⟩ := by");
                AppendProof(sb, mi, verifiedSet, extraUnfold: null);
                ob.LeanEndLine = Line() - 1;
                obligations.Add(ob);
                sb.AppendLine();
            }
        }

        foreach (var (m, pred, attr) in ensures)
        {
            var mi = _info[m];
            var name = $"{LeanName(m)}.ensures_{pred.Name}";
            var args = string.Join(" ", m.Parameters.Select(p => Ident(p.Name)));
            var ob = new Obligation(name, ObligationKind.Ensures, $"Postcondition '{pred.Name}' of '{m.Name}'",
                attr.ApplicationSyntaxReference!.GetSyntax().GetLocation())
            {
                LeanStartLine = Line(), Parameters = Params(m), Seeds = SeedsOf(m, pred),
                CheckTemplate = WithPre(mi, $"(match {LeanName(m)} {{ARGS}} with | .ok r => (match {LeanName(pred)} {{ARGS}} r with | .ok true => false | _ => true) | _ => false)"),
            };
            sb.AppendLine($"theorem {name} {Binders(m)}{Hyp(mi)} :");
            sb.AppendLine($"    ∀ result, {Call(m)} = .ok result → {LeanName(pred)} {args} result = .ok true := by");
            if (!mi.IsRecursive) sb.AppendLine("  intro result hresult");
            AppendProof(sb, mi, verifiedSet, extraUnfold: _info[pred]);
            ob.LeanEndLine = Line() - 1;
            obligations.Add(ob);
            sb.AppendLine();
        }

        return new Translation
        {
            LeanSource = sb.ToString(),
            DefsSource = defsSource,
            Obligations = obligations,
            Defs = defs,
            VerifiedMethodCount = verified.Count,
        };
    }

    /// <summary>Skeleton proof strategy: unfold every non-recursive def involved (transparent calls, decision Q6),
    /// functional induction for recursive methods, then the generic `lv_auto`.</summary>
    void AppendProof(StringBuilder sb, MethodInfo mi, HashSet<IMethodSymbol> verified, MethodInfo? extraUnfold)
    {
        var involved = Reachable(mi, verified: null).ToList();
        foreach (var inv in InvariantsUsedBy(mi.Symbol))
            if (_info.TryGetValue(inv, out var ii)) involved.AddRange(Reachable(ii, verified: null));
        if (extraUnfold is not null) involved.AddRange(Reachable(extraUnfold, verified: null));
        var unfold = involved.Where(x => !x.IsRecursive).Select(x => LeanName(x.Symbol))
            .Concat(involved.Where(x => x.RequiresDef is not null).Select(x => LeanName(x.Symbol) + ".requires"))
            .Distinct().ToList();
        var simp = unfold.Count == 0 ? "" : $"try simp only [{string.Join(", ", unfold)}] at *";
        if (mi.IsRecursive)
            sb.AppendLine($"  fun_induction {Call(mi.Symbol)} <;> ({(simp == "" ? "skip" : simp)}) <;> lv_auto");
        else
        {
            if (simp != "") sb.AppendLine($"  {simp}");
            sb.AppendLine("  lv_auto");
        }
    }

    /// <summary>The method and every method it (transitively) calls; when <paramref name="verified"/> is given,
    /// stop at other verified methods (their own obligations cover their sites).</summary>
    IEnumerable<MethodInfo> Reachable(MethodInfo root, HashSet<IMethodSymbol>? verified)
    {
        var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default) { root.Symbol };
        var stack = new Stack<MethodInfo>([root]);
        while (stack.Count > 0)
        {
            var x = stack.Pop();
            yield return x;
            foreach (var c in x.Callees)
                if (seen.Add(c) && (verified is null || !verified.Contains(c)))
                    stack.Push(_info[c]);
        }
    }

    IEnumerable<string> RequiresDefsReachable(MethodInfo mi) =>
        Reachable(mi, null).Where(x => x.RequiresDef is not null).Select(x => LeanName(x.Symbol) + ".requires");

    string Hyp(MethodInfo mi) => ValidityHyps(mi.Symbol) + InvariantHyps(mi.Symbol) + (mi.RequiresDef is null ? "" : $" (hpre : {LeanName(mi.Symbol)}.requires {Args(mi.Symbol)} = .ok true)");
    static string? ExceptionName(string kind) => kind switch
    {
        "overflow" => "OverflowException",
        "divideByZero" => "DivideByZeroException",
        _ => null,
    };

    static IReadOnlyList<decimal> SeedsOf(params IMethodSymbol[] methods) =>
        methods.SelectMany(m => m.DeclaringSyntaxReferences)
            .SelectMany(r => r.GetSyntax().DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.LiteralExpressionSyntax>())
            .Select(l => l.Token.Value)
            .Where(v => v is int or long or decimal)
            .Select(v => Convert.ToDecimal(v))
            .Distinct().ToList();

    string WithPre(MethodInfo mi, string body) => mi.RequiresDef is null ? body
        : $"(match {LeanName(mi.Symbol)}.requires {{ARGS}} with | .ok true => {body} | _ => false)";

    static IReadOnlyList<(string, ITypeSymbol)> Params(IMethodSymbol m) => m.Parameters.Select(p => (Ident(p.Name), p.Type)).ToList();
    static bool HasSelf(IMethodSymbol m) => !m.IsStatic && m.MethodKind != MethodKind.Constructor;
    static string Args(IMethodSymbol m) => string.Join(" ", (HasSelf(m) ? ["self"] : Array.Empty<string>()).Concat(m.Parameters.Select(p => Ident(p.Name))));
    static string Call(IMethodSymbol m) => Args(m).Length == 0 ? LeanName(m) : $"{LeanName(m)} {Args(m)}";

    // ---- defs ---------------------------------------------------------------------------------

    /// <summary>Scan mode: try to translate one method (and its callees). Null on success, else the blocker.</summary>
    public (string? Blocker, Location? At, int Sites) Probe(IMethodSymbol m)
    {
        try
        {
            Visit(m);
            return (null, null, _info.TryGetValue(m.OriginalDefinition, out var mi) ? mi.Sites.Count : 0);
        }
        catch (TranslationException ex) { return (ex.Message, ex.Location, 0); }
        catch (Exception ex) { return ("Translator crash: " + ex.GetType().Name + " " + ex.Message + " @ " + ex.StackTrace?.Split('\n').FirstOrDefault(l => l.Contains("LeanVerify.Tool"))?.Trim(), null, 0); }
    }

    void Visit(IMethodSymbol m)
    {
        m = m.OriginalDefinition;
        if (_info.ContainsKey(m)) return;
        if (_visiting.Contains(m)) return; // recursion: handled by the caller marking IsRecursive
        if (m.IsGenericMethod || m.ContainingType.IsGenericType)
            throw new TranslationException($"'{m.Name}' is generic (not supported yet)", Loc(m));
        if (m.MethodKind is MethodKind.Constructor && !IsModelType(m.ContainingType))
            throw new TranslationException($"Constructor of '{m.ContainingType.Name}', which is not an immutable value type", Loc(m));
        if (HasSelf(m) && !IsModelType(m.ContainingType) && !IsRecord(m.ContainingType))
            throw new TranslationException($"'{m.ContainingType.Name}' has mutable state, so its instance methods are outside the pure subset", Loc(m));
        if (m.IsAsync || m.IsExtern || m.MethodKind is MethodKind.LambdaMethod or MethodKind.LocalFunction)
            throw new TranslationException($"'{m.Name}' kind is not supported", Loc(m));
        var (bodyStmts, ctorInit) = BodyOf(m);
        foreach (var t in m.Parameters.Select(p => p.Type)) NoteType(t, Loc(m));
        if (m.MethodKind != MethodKind.Constructor && m.ReturnType.SpecialType != SpecialType.System_Void) NoteType(m.ReturnType, Loc(m));
        if (HasSelf(m) || m.MethodKind == MethodKind.Constructor) NoteType(m.ContainingType, Loc(m));
        if (m.RefKind != RefKind.None || m.Parameters.Any(p => p.RefKind is RefKind.Ref or RefKind.Out))
            throw new TranslationException($"'{m.Name}' has ref/out parameters (not supported)", Loc(m));

        _visiting.Add(m);
        // Visit callees first so defs are emitted in dependency order.
        foreach (var target in CalleesOf(ctorInit is null ? bodyStmts : bodyStmts.Prepend(ctorInit)).Concat(FieldInitializerCallees(m)))
        {
            if (_visiting.Contains(target) && !SymbolEqualityComparer.Default.Equals(target, m))
                throw new TranslationException($"Mutual recursion ('{m.Name}' ↔ '{target.Name}') is not supported yet", Loc(m));
            Visit(target);
        }
        _visiting.Remove(m);

        var mi = new MethodInfo { Symbol = m, IsCtor = m.MethodKind == MethodKind.Constructor };
        _info[m] = mi;
        var saved = (_current, _nextTemp);
        _current = mi;
        _nextTemp = 1;
        var prologue = new Block();
        if (mi.IsCtor)
        {
            var type = m.ContainingType;
            var fields = InstanceFields(type);
            foreach (var f in fields)
                prologue.Add($"let f_{FieldName(f)} : {LeanType(f.Type, Loc(m))} := default");
            foreach (var f in fields)
                if (f.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is VariableDeclaratorSyntax { Initializer: { } fi })
                    prologue.Add($"let f_{FieldName(f)} := {Expr(compilation.GetSemanticModel(fi.SyntaxTree).GetOperation(fi.Value)!, prologue)}");
            if (ctorInit is not null)
            {
                var other = CallDef(ctorInit.TargetMethod, ctorInit.Arguments.Select(a => Expr(a.Value, prologue)).ToList(), ctorInit, prologue);
                foreach (var f in fields) prologue.Add($"let f_{FieldName(f)} := {other}.{FieldName(f)}");
            }
            mi.EndTerm = fields.Count == 0 ? $"pure (default : {TypeName(type)})" : $"pure ({TypeName(type)}.mk {string.Join(" ", fields.Select(f => "f_" + FieldName(f)))})";
        }
        else if (m.ReturnType.SpecialType == SpecialType.System_Void) mi.EndTerm = "pure ()";

        var stmts = bodyStmts;
        var requires = new List<IOperation>();
        // Leading Contract.* calls are specification, not code.
        while (stmts.Count > 0 && stmts[0] is IExpressionStatementOperation { Operation: IInvocationOperation inv }
               && inv.TargetMethod.ContainingType.ToDisplayString() == ContractType)
        {
            switch (inv.TargetMethod.Name)
            {
                case "Requires": requires.Add(inv.Arguments[0].Value); break;
                case "Decreases":
                    var measure = new Block();
                    var term = Expr(inv.Arguments[0].Value, measure);
                    if (!measure.IsEmpty)
                        throw new TranslationException("Decreases measure must not throw", inv.Syntax.GetLocation());
                    mi.Measure = $"({term}).toInt.toNat";
                    mi.DecreasesLocation = inv.Syntax.GetLocation();
                    break;
                default:
                    throw new TranslationException($"Contract.{inv.TargetMethod.Name} is not supported yet", inv.Syntax.GetLocation());
            }
            stmts.RemoveAt(0);
        }
        foreach (var s in stmts)
            foreach (var d in s.DescendantsAndSelf().OfType<IInvocationOperation>())
                if (d.TargetMethod.ContainingType.ToDisplayString() == ContractType)
                    throw new TranslationException("Contract calls must come first in the method body", d.Syntax.GetLocation());

        if (requires.Count > 0)
        {
            var rb = new Block();
            var cond = Conjunction(requires, rb);
            rb.Add($"pure {cond}");
            mi.RequiresDef = $"def {LeanName(m)}.requires {Binders(m)} : Result Bool := do\n{Render(rb, 1)}\n";
        }

        var b = new Block();
        b.Lines.AddRange(prologue.Lines);
        Stmts(stmts, b);
        mi.Body = Render(b, 1);
        _defOrder.Add(mi);
        (_current, _nextTemp) = saved;
    }

    /// <summary>Short-circuit conjunction of contract conditions, so a later one may rely on an earlier one.</summary>
    string Conjunction(List<IOperation> conds, Block b)
    {
        var first = Expr(conds[0], b);
        if (conds.Count == 1) return first;
        var rest = new Block();
        var restTerm = Conjunction(conds.Skip(1).ToList(), rest);
        if (rest.IsEmpty) return $"({first} && {restTerm})";
        var t = Temp();
        rest.Add($"pure {restTerm}");
        b.Add($"let {t} ← if {first} then do");
        foreach (var l in rest.Lines) b.Add("    " + l);
        b.Add("  else pure false");
        return t;
    }

    static string Render(Block b, int indent) => string.Join("\n", b.Lines.Select(l => new string(' ', indent * 2) + l));

    string Temp() => $"t{_nextTemp++}";

    Site NewSite(string kind, string description, IOperation at)
    {
        var s = new Site(_nextSite++, kind, description, at.Syntax.GetLocation(), _current.Symbol);
        _current.Sites.Add(s);
        return s;
    }

    /// <summary>Statements in continuation style: an `if` without `else` takes the rest of the block into both branches.</summary>
    void Stmts(List<IOperation> stmts, Block b)
    {
        if (stmts.Count == 0)
        {
            if (_current.EndTerm is { } end) { b.Add(end); return; }
            throw new TranslationException($"'{_current.Symbol.Name}' can reach the end of a non-void method body", Loc(_current.Symbol));
        }
        var s = stmts[0];
        var rest = stmts.Skip(1).ToList();
        if (TryObjectModelStmt(s, rest, b)) return;
        switch (s)
        {
            case IReturnOperation { ReturnedValue: { } v }:
                var ret = Expr(v, b);
                // Peephole: `let tN ← X; pure tN` ⇒ `X` (tail position). Keeps proofs free of a bind layer.
                var bindAt = b.Lines.FindLastIndex(l => l.StartsWith($"let {ret} ← "));
                if (bindAt >= 0 && b.Lines.Skip(bindAt + 1).All(l => l.StartsWith(" ")))
                    b.Lines[bindAt] = b.Lines[bindAt][$"let {ret} ← ".Length..];
                else
                    b.Add($"pure {ret}");
                return;
            case IBlockOperation blk:
                Stmts([.. blk.Operations, .. rest], b);
                return;
            case IConditionalOperation c:
                var cond = Expr(c.Condition, b);
                var tb = new Block();
                Stmts(Flatten(c.WhenTrue).Concat(rest).ToList(), tb);
                var fb = new Block();
                Stmts((c.WhenFalse is null ? [] : Flatten(c.WhenFalse)).Concat(rest).ToList(), fb);
                b.Add($"if {cond} then");
                foreach (var l in tb.Lines) b.Add("  " + l);
                b.Add("else");
                foreach (var l in fb.Lines) b.Add("  " + l);
                return;
            case IVariableDeclarationGroupOperation g:
                foreach (var decl in g.Declarations)
                    foreach (var d in decl.Declarators)
                    {
                        var init = d.Initializer?.Value ?? decl.Initializer?.Value
                            ?? throw new TranslationException("Locals must be initialised", d.Syntax.GetLocation());
                        NoteType(d.Symbol.Type, d.Syntax.GetLocation());
                        b.Add($"let {Ident(d.Symbol.Name)} : {LeanType(d.Symbol.Type, d.Syntax.GetLocation())} := {Expr(init, b)}");
                    }
                Stmts(rest, b);
                return;
            case IExpressionStatementOperation { Operation: ISimpleAssignmentOperation { Target: ILocalReferenceOperation l } a }:
                b.Add($"let {Ident(l.Local.Name)} := {Expr(a.Value, b)}");
                Stmts(rest, b);
                return;
            case ISwitchOperation:
                throw new TranslationException("switch *statements* are not supported yet — use a switch expression", s.Syntax.GetLocation());
            default:
                throw new TranslationException($"Statement '{s.Kind}' is outside the walking-skeleton subset", s.Syntax.GetLocation());
        }
    }

    static IEnumerable<IOperation> Flatten(IOperation op) => op is IBlockOperation b ? b.Operations : [op];

    /// <summary>Translate an expression to a *pure* Lean term, emitting `let tN ← …` lines into <paramref name="b"/>
    /// for anything that can fault.</summary>
    string Expr(IOperation op, Block b)
    {
        if (TryDecimal(op, b, out var decimalTerm)) return decimalTerm;
        if (TryObjectModel(op, b, out var objectTerm)) return objectTerm;
        if (TryNumeric(op, b, out var numericTerm)) return numericTerm;
        switch (op)
        {
            case ILiteralOperation { ConstantValue: { HasValue: true, Value: bool v } }: return v ? "true" : "false";
            case ILiteralOperation { ConstantValue.HasValue: true } lit:
                return Num(lit.ConstantValue.Value!, lit.Type!, lit);
            case IParameterReferenceOperation p: return Ident(p.Parameter.Name);
            case ILocalReferenceOperation l: return Ident(l.Local.Name);
            case IParenthesizedOperation p: return Expr(p.Operand, b);
            case IConversionOperation { Conversion.IsIdentity: true } c: return Expr(c.Operand, b);
            case IConversionOperation { ConstantValue.HasValue: true } c when c.Type is not null:
                return Num(c.ConstantValue.Value!, c.Type, c);
            case IUnaryOperation { OperatorKind: UnaryOperatorKind.Not } u: return $"(!{Expr(u.Operand, b)})";
            case IUnaryOperation { OperatorKind: UnaryOperatorKind.Minus, IsChecked: false } u: return $"(-{Expr(u.Operand, b)})";
            case IUnaryOperation { OperatorKind: UnaryOperatorKind.Plus } u: return Expr(u.Operand, b);
            case IBinaryOperation bin: return Binary(bin, b);
            case IConditionalOperation { WhenFalse: not null } c:
            {
                var cond = Expr(c.Condition, b);
                var tb = new Block();
                var t = Expr(c.WhenTrue, tb);
                var fb = new Block();
                var f = Expr(c.WhenFalse, fb);
                if (tb.IsEmpty && fb.IsEmpty) return $"(if {cond} then {t} else {f})";
                return BindIf(b, cond, tb, t, fb, f);
            }
            case IInvocationOperation inv:
            {
                var args = new List<string>();
                if (inv.Instance is { } ins && !inv.TargetMethod.IsStatic) args.Add(Expr(ins, b));
                args.AddRange(ArgumentValues(inv.Arguments, b));
                return CallDef(inv.TargetMethod, args, inv, b);
            }
            case ISwitchExpressionOperation sw: return Switch(sw, b);
            case IPropertyReferenceOperation { Instance: { } inst } prop when IsRecord(inst.Type):
                return $"{Expr(inst, b)}.{Ident(prop.Property.Name)}";
            case IObjectCreationOperation oc when IsRecord(oc.Type) && oc.Constructor is { } ctor:
            {
                NoteType(oc.Type!, oc.Syntax.GetLocation());
                var fields = RecordFields((INamedTypeSymbol)oc.Type!).ToList();
                if (oc.Initializer is not null || ctor.Parameters.Length != fields.Count)
                    throw new TranslationException("Only positional record construction is supported", oc.Syntax.GetLocation());
                var args = ArgumentValues(oc.Arguments, b);
                var built = $"({TypeName((INamedTypeSymbol)oc.Type!)}.mk {string.Join(" ", args)})";
                CheckInvariantAt(built, oc.Type!, oc, b);
                return built;
            }
            case IWithOperation w when IsRecord(w.Type):
            {
                var src = Expr(w.Operand, b);
                var sets = w.Initializer!.Initializers.Select(i => i switch
                {
                    ISimpleAssignmentOperation { Target: IPropertyReferenceOperation p } a => $"{Ident(p.Property.Name)} := {Expr(a.Value, b)}",
                    _ => throw new TranslationException("Unsupported 'with' initializer", i.Syntax.GetLocation()),
                });
                var updated = $"{{ {src} with {string.Join(", ", sets)} }}";
                CheckInvariantAt(updated, w.Type!, w, b);
                return updated;
            }
            default:
                throw new TranslationException($"Expression '{op.Kind}' ({op.Syntax}) is outside the walking-skeleton subset", op.Syntax.GetLocation());
        }
    }

    /// <summary>Roslyn lists arguments in evaluation order, which for named arguments is source order. Evaluate
    /// them in that order (a fault or throw in one stops the rest), then pass the values in parameter order.</summary>
    List<string> ArgumentValues(IEnumerable<IArgumentOperation> arguments, Block b) =>
        arguments.Select(a => (Ordinal: a.Parameter?.Ordinal ?? 0, Term: Expr(a.Value, b))).ToList()
            .OrderBy(a => a.Ordinal).Select(a => a.Term).ToList();

    bool HasRequires(IMethodSymbol m)
    {
        if (m.DeclaringSyntaxReferences.Length == 0) return false;
        return BodyOf(m).Stmts
            .TakeWhile(s => s is IExpressionStatementOperation { Operation: IInvocationOperation inv } && inv.TargetMethod.ContainingType.ToDisplayString() == ContractType)
            .Any(s => ((IInvocationOperation)((IExpressionStatementOperation)s).Operation).TargetMethod.Name == "Requires");
    }

    IEnumerable<IMethodSymbol> FieldInitializerCallees(IMethodSymbol m)
    {
        if (m.MethodKind != MethodKind.Constructor) return [];
        var inits = InstanceFields(m.ContainingType)
            .Select(f => f.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax())
            .OfType<VariableDeclaratorSyntax>().Where(v => v.Initializer is not null)
            .Select(v => compilation.GetSemanticModel(v.SyntaxTree).GetOperation(v.Initializer!.Value)!).ToList();
        return CalleesOf(inits);
    }

    string BindIf(Block b, string cond, Block tb, string t, Block fb, string f)
    {
        var tmp = Temp();
        tb.Add($"pure {t}");
        fb.Add($"pure {f}");
        b.Add($"let {tmp} ← if {cond} then do");
        foreach (var l in tb.Lines) b.Add("    " + l);
        b.Add("  else do");
        foreach (var l in fb.Lines) b.Add("    " + l);
        return tmp;
    }

    string Switch(ISwitchExpressionOperation sw, Block b)
    {
        var v = Expr(sw.Value, b);
        // Build the arm chain from the last arm backwards.
        Block? elseBlock = null;
        string? elseTerm = null;
        var exhaustive = false;
        foreach (var arm in sw.Arms.Reverse())
        {
            var cond = Pattern(arm.Pattern, v, sw.Value.Type!);
            var ab = new Block();
            if (arm.Guard is not null)
            {
                var gb = new Block();
                var g = Expr(arm.Guard, gb);
                if (!gb.IsEmpty) throw new TranslationException("Switch guards must not throw", arm.Guard.Syntax.GetLocation());
                cond = cond == "true" ? g : $"({cond} && {g})";
            }
            var term = Expr(arm.Value, ab);
            if (cond == "true" && elseBlock is null)
            {
                (elseBlock, elseTerm, exhaustive) = (ab, term, true);
                continue;
            }
            if (elseBlock is null)
            {
                var site = NewSite("switchNoMatch", "Switch expression may not match (SwitchExpressionException)", sw);
                elseBlock = new Block();
                elseBlock.Add($"fault .switchNoMatch {site.Id}");
                elseTerm = null;
            }
            var nb = new Block();
            ab.Add($"pure {term}");
            nb.Add($"if {cond} then do");
            foreach (var l in ab.Lines) nb.Add("    " + l);
            nb.Add("  else do");
            if (elseTerm is not null) elseBlock.Add($"pure {elseTerm}");
            foreach (var l in elseBlock.Lines) nb.Add("    " + l);
            (elseBlock, elseTerm) = (nb, null);
        }
        _ = exhaustive;
        if (elseBlock is null) throw new TranslationException("Empty switch", sw.Syntax.GetLocation());
        if (elseTerm is not null && elseBlock.IsEmpty) return elseTerm; // a lone discard arm
        if (elseTerm is not null) elseBlock.Add($"pure {elseTerm}");
        var t = Temp();
        b.Add($"let {t} ← do");
        foreach (var l in elseBlock.Lines) b.Add("    " + l);
        return t;
    }

    string Pattern(IPatternOperation p, string v, ITypeSymbol type)
    {
        // Decimal patterns compare by value (units), like C# does.
        var (lhs, wrap) = IsDecimal(type) ? ($"{v}.units", (Func<string, string>)(c => $"{c}.units")) : (v, (Func<string, string>)(c => c));
        return p switch
        {
            IDiscardPatternOperation => "true",
            IConstantPatternOperation c => $"(decide ({lhs} = {wrap(ConstTerm(c.Value))}))",
            IRelationalPatternOperation r => r.OperatorKind switch
            {
                BinaryOperatorKind.LessThan => $"(decide ({lhs} < {wrap(ConstTerm(r.Value))}))",
                BinaryOperatorKind.LessThanOrEqual => $"(decide ({lhs} ≤ {wrap(ConstTerm(r.Value))}))",
                BinaryOperatorKind.GreaterThan => $"(decide ({lhs} > {wrap(ConstTerm(r.Value))}))",
                BinaryOperatorKind.GreaterThanOrEqual => $"(decide ({lhs} ≥ {wrap(ConstTerm(r.Value))}))",
                _ => throw new TranslationException("Unsupported relational pattern", p.Syntax.GetLocation()),
            },
            IBinaryPatternOperation { OperatorKind: BinaryOperatorKind.And } a => $"({Pattern(a.LeftPattern, v, type)} && {Pattern(a.RightPattern, v, type)})",
            IBinaryPatternOperation { OperatorKind: BinaryOperatorKind.Or } o => $"({Pattern(o.LeftPattern, v, type)} || {Pattern(o.RightPattern, v, type)})",
            INegatedPatternOperation n => $"(!{Pattern(n.Pattern, v, type)})",
            _ => throw new TranslationException($"Pattern '{p.Kind}' is outside the walking-skeleton subset", p.Syntax.GetLocation()),
        };
    }

    string ConstTerm(IOperation op)
    {
        var b = new Block();
        var t = Expr(op, b);
        if (!b.IsEmpty) throw new TranslationException("Pattern constants must be constant", op.Syntax.GetLocation());
        return t;
    }

    string Binary(IBinaryOperation bin, Block b)
    {
        if (bin.OperatorMethod is { } opm)
        {
            if (bin.LeftOperand.Type is INamedTypeSymbol { IsRecord: true } && (IsRecord(bin.LeftOperand.Type) || IsModelType(bin.LeftOperand.Type))
                && opm.IsImplicitlyDeclared && bin.OperatorKind is BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals)
            {
                RequireFieldwiseEquality((INamedTypeSymbol)bin.LeftOperand.Type!, bin.Syntax.GetLocation());
                var (rl, rr) = (Expr(bin.LeftOperand, b), Expr(bin.RightOperand, b));
                var eq = RecordEquality((INamedTypeSymbol)bin.LeftOperand.Type!, rl, rr);
                return bin.OperatorKind == BinaryOperatorKind.Equals ? eq : $"(!{eq})";
            }
            throw new TranslationException("User-defined operators are not supported", bin.Syntax.GetLocation());
        }

        // && and || short-circuit: the right operand's faults only happen when it is evaluated.
        if (bin.OperatorKind is BinaryOperatorKind.ConditionalAnd or BinaryOperatorKind.ConditionalOr)
        {
            var left = Expr(bin.LeftOperand, b);
            var rb = new Block();
            var right = Expr(bin.RightOperand, rb);
            var and = bin.OperatorKind == BinaryOperatorKind.ConditionalAnd;
            if (rb.IsEmpty) return and ? $"({left} && {right})" : $"({left} || {right})";
            var other = new Block();
            return and ? BindIf(b, left, rb, right, other, "false") : BindIf(b, left, other, "true", rb, right);
        }

        var (l, r) = (Expr(bin.LeftOperand, b), Expr(bin.RightOperand, b));
        var isI32 = bin.Type?.SpecialType == SpecialType.System_Int32;
        string Faulting(string fn, string kind, string what)
        {
            if (!isI32) throw new TranslationException($"{what} on '{bin.Type}' needs a prelude model (only int so far)", bin.Syntax.GetLocation());
            var t = Temp();
            var site = NewSite(kind, what, bin);
            b.Add($"let {t} ← I32.{fn} {l} {r} {site.Id}");
            return t;
        }
        switch (bin.OperatorKind)
        {
            case BinaryOperatorKind.Add when bin.IsChecked:
                return Faulting("checkedAdd", "overflow", "checked '+' may overflow (OverflowException)");
            case BinaryOperatorKind.Subtract when bin.IsChecked:
                return Faulting("checkedSub", "overflow", "checked '-' may overflow (OverflowException)");
            case BinaryOperatorKind.Multiply when bin.IsChecked:
                return Faulting("checkedMul", "overflow", "checked '*' may overflow (OverflowException)");
            case BinaryOperatorKind.Divide or BinaryOperatorKind.Remainder:
            {
                if (!isI32) throw new TranslationException("'/' and '%' only have a prelude model for int so far", bin.Syntax.GetLocation());
                var fn = bin.OperatorKind == BinaryOperatorKind.Divide ? "div" : "rem";
                var sym = fn == "div" ? "/" : "%";
                var t = Temp();
                // One site, two obligations: divide-by-zero and MinValue / -1.
                var site = NewSite("divideByZero", $"'{sym}' may divide by zero (DivideByZeroException)", bin);
                _current.Sites.Add(site with { FaultKind = "overflow", Description = $"'{sym}' may overflow on int.MinValue {sym} -1 (OverflowException)" });
                b.Add($"let {t} ← I32.{fn} {l} {r} {site.Id}");
                return t;
            }
            case BinaryOperatorKind.Add: return $"({l} + {r})";
            case BinaryOperatorKind.Subtract: return $"({l} - {r})";
            case BinaryOperatorKind.Multiply: return $"({l} * {r})";
            case BinaryOperatorKind.LessThan: return $"(decide ({l} < {r}))";
            case BinaryOperatorKind.LessThanOrEqual: return $"(decide ({l} ≤ {r}))";
            case BinaryOperatorKind.GreaterThan: return $"(decide ({l} > {r}))";
            case BinaryOperatorKind.GreaterThanOrEqual: return $"(decide ({l} ≥ {r}))";
            case BinaryOperatorKind.Equals: return $"(decide ({l} = {r}))";
            case BinaryOperatorKind.NotEquals: return $"(decide ({l} ≠ {r}))";
            case BinaryOperatorKind.And when bin.Type?.SpecialType == SpecialType.System_Boolean: return $"({l} && {r})";
            case BinaryOperatorKind.Or when bin.Type?.SpecialType == SpecialType.System_Boolean: return $"({l} || {r})";
            default:
                throw new TranslationException($"Operator '{bin.OperatorKind}' is outside the walking-skeleton subset", bin.Syntax.GetLocation());
        }
    }

    string Num(object value, ITypeSymbol type, IOperation at) =>
        type.SpecialType == SpecialType.System_Boolean ? ((bool)value ? "true" : "false")
        : $"({value} : {LeanType(type, at.Syntax.GetLocation())})";

    // ---- names and types ----------------------------------------------------------------------

    /// <summary>A *positional* record struct (`record struct P(int X, int Y)`): fields are its positional properties.
    /// Non-positional records are modelled like any other immutable value type.</summary>
    static bool IsRecord(ITypeSymbol? t) => t is INamedTypeSymbol { IsRecord: true, IsValueType: true } n
        && n.DeclaringSyntaxReferences.Any(r => r.GetSyntax() is Microsoft.CodeAnalysis.CSharp.Syntax.RecordDeclarationSyntax { ParameterList: not null });

    static IEnumerable<IPropertySymbol> RecordFields(INamedTypeSymbol r)
    {
        var ctor = r.InstanceConstructors.FirstOrDefault(c => c.Parameters.Length > 0 && !c.IsImplicitlyDeclared)
            ?? r.InstanceConstructors.First(c => c.Parameters.Length > 0);
        return ctor.Parameters.Select(p => r.GetMembers(p.Name).OfType<IPropertySymbol>().Single());
    }

    void NoteType(ITypeSymbol t, Location at)
    {
        if (t is INamedTypeSymbol n && IsRecord(n))
        {
            if (!n.IsReadOnly) throw new TranslationException($"Record struct '{n.Name}' must be 'readonly' (no mutation)", at);
            if (_records.Contains(n, SymbolEqualityComparer.Default)) return;
            foreach (var f in RecordFields(n)) NoteType(f.Type, at);
            _records.Add(n);
        }
        else if (IsModelType(t))
        {
            var n2 = (INamedTypeSymbol)t;
            if (_records.Contains(n2, SymbolEqualityComparer.Default) || _noting.Contains(n2)) return;
            _noting.Add(n2);
            foreach (var (_, ft) in StructFields(n2)) NoteType(ft, at);
            _noting.Remove(n2);
            _records.Add(n2);
        }
        else LeanType(t, at);
    }

    readonly HashSet<INamedTypeSymbol> _noting = new(SymbolEqualityComparer.Default);

    static void RequireStatic(IMethodSymbol m)
    {
        if (!m.IsStatic || m.IsGenericMethod || m.ContainingType.IsGenericType)
            throw new TranslationException($"'{m.Name}' must be a non-generic static method (walking skeleton)", Loc(m));
    }

    static void CheckPredicateShape(IMethodSymbol m, IMethodSymbol pred, Location at)
    {
        var expected = m.Parameters.Select(p => p.Type).Append(m.ReturnType).ToList();
        if (pred.ReturnType.SpecialType != SpecialType.System_Boolean
            || pred.Parameters.Length != expected.Count
            || !pred.Parameters.Select(p => p.Type).SequenceEqual(expected, SymbolEqualityComparer.Default))
            throw new TranslationException(
                $"Ensures predicate '{pred.Name}' must be 'static bool {pred.Name}({string.Join(", ", expected.Select(t => t.ToDisplayString()))})' — the method's parameters followed by its result",
                at);
    }

    static Location Loc(IMethodSymbol m) => m.Locations.FirstOrDefault() ?? Location.None;

    static string LeanName(IMethodSymbol m) => m.MethodKind == MethodKind.Constructor ? CtorName(m)
        : string.Join(".", m.ContainingType.ToDisplayString().Split('.').Append(Sanitize(MemberName(m))).Select(Ident));

    /// <summary>A type's conversion operators all share a metadata name, differing only by types.</summary>
    static string MemberName(IMethodSymbol m) => m.MethodKind == MethodKind.Conversion
        ? $"{m.Name}_{m.Parameters[0].Type.ToDisplayString()}_{m.ReturnType.ToDisplayString()}" : m.Name;

    static string ReturnType(IMethodSymbol m) => m.MethodKind == MethodKind.Constructor
        ? TypeName(m.ContainingType) : LeanType(m.ReturnType, Loc(m));

    static string TypeName(INamedTypeSymbol t) => string.Join(".", t.ToDisplayString().Split('.').Select(Ident));

    static string Ident(string s) => LeanKeywords.Contains(s) ? $"«{s}»" : s;

    static string Binders(IMethodSymbol m) =>
        string.Join(" ", (HasSelf(m) ? [$"(self : {LeanType(m.ContainingType, Loc(m))})"] : Array.Empty<string>())
            .Concat(m.Parameters.Select(p => $"({Ident(p.Name)} : {LeanType(p.Type, p.Locations.FirstOrDefault() ?? Loc(m))})")));

    static string LeanType(ITypeSymbol t, Location at) => (Underlying(t) ?? t).SpecialType switch
    {
        SpecialType.System_Int32 => "Int32",
        SpecialType.System_Int64 => "Int64",
        SpecialType.System_UInt32 => "UInt32",
        SpecialType.System_UInt64 => "UInt64",
        SpecialType.System_Boolean => "Bool",
        SpecialType.System_Decimal => "Dec",
        SpecialType.System_Void => "Unit",
        SpecialType.System_Int16 => "Int16",
        SpecialType.System_UInt16 => "UInt16",
        SpecialType.System_SByte => "Int8",
        SpecialType.System_Byte => "UInt8",
        _ when IsRecord(t) || IsModelType(t) => TypeName((INamedTypeSymbol)t),
        _ => throw new TranslationException($"Type '{t.ToDisplayString()}' is outside the walking-skeleton subset", at),
    };
}
