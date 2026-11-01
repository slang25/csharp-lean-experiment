// PROTOTYPE (phase 5) — type invariants. A static `bool` predicate marked [InvariantFor(typeof(T))] is the
// invariant of T: assumed for every parameter and `self` of type T, and proven at every construction site
// (`new T(...)`) in translated code. Constructions outside translated code are a stated trust boundary.
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Operations;

namespace LeanVerify.Tool;

sealed partial class Translator
{
    Dictionary<INamedTypeSymbol, IMethodSymbol>? _invariants;

    Dictionary<INamedTypeSymbol, IMethodSymbol> Invariants => _invariants ??= FindInvariants();

    Dictionary<INamedTypeSymbol, IMethodSymbol> FindInvariants()
    {
        var map = new Dictionary<INamedTypeSymbol, IMethodSymbol>(SymbolEqualityComparer.Default);
        foreach (var m in Scan.Methods(compilation))
            foreach (var a in m.GetAttributes().Where(a => a.AttributeClass?.Name == "InvariantForAttribute"))
                if (a.ConstructorArguments.FirstOrDefault().Value is INamedTypeSymbol t
                    && m.IsStatic && m.Parameters.Length == 1 && m.ReturnType.SpecialType == SpecialType.System_Boolean)
                    map[t] = m;
        return map;
    }

    IMethodSymbol? InvariantOf(ITypeSymbol? t) =>
        t is INamedTypeSymbol n && Invariants.TryGetValue(n, out var inv) && !SymbolEqualityComparer.Default.Equals(inv, _current?.Symbol) ? inv : null;

    /// <summary>After constructing a value of an invariant-carrying type, prove the invariant holds.</summary>
    void CheckInvariantAt(string term, ITypeSymbol type, IOperation at, Block b)
    {
        if (InvariantOf(type) is not { } inv || Invariants.Values.Contains(_current.Symbol, SymbolEqualityComparer.Default)) return;
        _current.Callees.Add(inv);
        var site = NewSite("invariant", $"may construct an invalid {type.Name} (breaks its invariant {inv.Name})", at);
        b.Add($"let _ ← checkInv ({LeanName(inv)} {term}) {site.Id}");
    }

    /// <summary>Hypotheses: the invariant holds for `self` and every parameter of an invariant-carrying type.</summary>
    string InvariantHyps(IMethodSymbol m)
    {
        var parts = new List<string>();
        if (HasSelf(m) && Invariants.TryGetValue(m.ContainingType, out var si))
            parts.Add($" (hinv_self : {LeanName(si)} self = .ok true)");
        foreach (var p in m.Parameters)
            if (p.Type is INamedTypeSymbol pt && Invariants.TryGetValue(pt, out var pi))
                parts.Add($" (hinv_{Sanitize(p.Name)} : {LeanName(pi)} {Ident(p.Name)} = .ok true)");
        return string.Concat(parts);
    }

    /// <summary>Invariant predicates a method's hypotheses mention (their defs must exist and be unfolded in proofs).</summary>
    IEnumerable<IMethodSymbol> InvariantsUsedBy(IMethodSymbol m) =>
        (HasSelf(m) ? [m.ContainingType] : Array.Empty<ITypeSymbol>()).Concat(m.Parameters.Select(p => p.Type))
            .OfType<INamedTypeSymbol>().Where(Invariants.ContainsKey).Select(t => Invariants[t]);
}
