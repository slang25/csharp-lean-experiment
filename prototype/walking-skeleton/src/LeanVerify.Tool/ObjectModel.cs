// PROTOTYPE (phase 4) — real-code object model.
// Readonly structs and classes whose instance fields are all readonly become Lean structures of their
// fields. Instance methods, property getters and user-defined operators become defs taking `self`.
// Constructors become defs that collect field assignments. Constants are inlined; static readonly
// fields inline their initialiser. `throw` is an *intentional* fault (site kind `thrown`), which gets
// no proof obligation, so guard clauses aren't reported.
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

namespace LeanVerify.Tool;

sealed partial class Translator
{
    /// <summary>A source type modelled as an immutable value: readonly struct, or class with only readonly fields.</summary>
    static bool IsModelType(ITypeSymbol? t) =>
        t is INamedTypeSymbol { IsGenericType: false } n && !IsRecord(n)
        && n.TypeKind is TypeKind.Struct or TypeKind.Class
        && n.DeclaringSyntaxReferences.Length > 0
        && n.SpecialType == SpecialType.None
        && InstanceFields(n).All(f => f.IsReadOnly || n.IsReadOnly)
        && (n.TypeKind == TypeKind.Struct || n.IsSealed || n.IsAbstract || true);

    /// <summary>Instance fields (including auto-property backing fields), base classes first.</summary>
    static List<IFieldSymbol> InstanceFields(INamedTypeSymbol t)
    {
        var chain = new List<INamedTypeSymbol>();
        for (var c = t; c is not null && c.SpecialType != SpecialType.System_Object && c.SpecialType != SpecialType.System_ValueType; c = c.BaseType)
            chain.Insert(0, c);
        return chain.SelectMany(c => c.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic && !f.IsConst)).ToList();
    }

    /// <summary>A member written in source (not one the compiler synthesised, e.g. a record's `==`).</summary>
    static bool IsUserMember(IMethodSymbol m) =>
        !m.IsImplicitlyDeclared && m.DeclaringSyntaxReferences.Length > 0
        && m.DeclaringSyntaxReferences[0].GetSyntax() is BaseMethodDeclarationSyntax or AccessorDeclarationSyntax or ArrowExpressionClauseSyntax;

    static string FieldName(IFieldSymbol f) => Ident(Sanitize(f.AssociatedSymbol?.Name ?? f.Name));

    /// <summary>A constructor's local for a field. Built without guillemets: `f_«end»` isn't a Lean identifier.</summary>
    static string CtorLocal(IFieldSymbol f) => "f_" + FieldName(f).Trim('«', '»');

    static string Sanitize(string s) => new string(s.Select(ch => char.IsLetterOrDigit(ch) || ch == '_' ? ch : '_').ToArray()).TrimStart('_') is { Length: > 0 } r ? r : "f";

    /// <summary>Fields of a structure we emit: records use their positional properties, other types their instance fields.</summary>
    static List<(string Name, ITypeSymbol Type)> StructFields(INamedTypeSymbol t) =>
        IsRecord(t)
            ? RecordFields(t).Select(p => (Ident(p.Name), p.Type)).ToList()
            : InstanceFields(t).Select(f => (FieldName(f), f.Type)).ToList();

    static bool IsAutoProperty(IPropertySymbol p) =>
        p.ContainingType.GetMembers().OfType<IFieldSymbol>().Any(f => SymbolEqualityComparer.Default.Equals(f.AssociatedSymbol, p));

    static string CtorName(IMethodSymbol ctor)
    {
        var index = ctor.ContainingType.InstanceConstructors.ToList().FindIndex(c => SymbolEqualityComparer.Default.Equals(c, ctor));
        return $"{TypeName(ctor.ContainingType)}.ctor{index}";
    }

    /// <summary>The statements of a method-like symbol, plus a constructor's `: this(...)` initializer if any.</summary>
    (List<IOperation> Stmts, IInvocationOperation? CtorInit) BodyOf(IMethodSymbol m)
    {
        var syntax = m.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax()
            ?? throw new TranslationException($"'{m.Name}' has no source to translate (only methods in this project can be called)", Loc(m));
        var model = compilation.GetSemanticModel(syntax.SyntaxTree);
        switch (model.GetOperation(syntax))
        {
            case IMethodBodyOperation mb:
                return ((mb.BlockBody ?? mb.ExpressionBody ?? throw new TranslationException($"'{m.Name}' has no body", Loc(m))).Operations.ToList(), null);
            case IConstructorBodyOperation cb:
                var init = cb.Initializer is IExpressionStatementOperation { Operation: IInvocationOperation i } ? i : null;
                if (init is not null && !SymbolEqualityComparer.Default.Equals(init.TargetMethod.ContainingType, m.ContainingType)
                    && InstanceFields(init.TargetMethod.ContainingType).Count > 0)
                    throw new TranslationException("Constructors that call a base constructor with fields are not supported yet", init.Syntax.GetLocation());
                if (init is not null && !SymbolEqualityComparer.Default.Equals(init.TargetMethod.ContainingType, m.ContainingType)) init = null;
                return ((cb.BlockBody ?? cb.ExpressionBody)?.Operations.ToList() ?? [], init);
            case IBlockOperation blk: // expression-bodied property: `int X => expr;`
                return (blk.Operations.ToList(), null);
            default:
                throw new TranslationException($"Could not get the body of '{m.Name}'", Loc(m));
        }
    }

    /// <summary>Everything a body depends on that must be translated first.</summary>
    IEnumerable<IMethodSymbol> CalleesOf(IEnumerable<IOperation> roots, HashSet<IFieldSymbol>? seenFields = null)
    {
        seenFields ??= new(SymbolEqualityComparer.Default);
        foreach (var op in roots.SelectMany(r => r.DescendantsAndSelf()))
        {
            switch (op)
            {
                case IInvocationOperation inv when inv.TargetMethod.ContainingType.ToDisplayString() != ContractType && !IsIntrinsic(inv.TargetMethod):
                    yield return inv.TargetMethod.OriginalDefinition;
                    break;
                case IBinaryOperation { OperatorMethod: { } om } when IsUserMember(om):
                    yield return om;
                    break;
                case IUnaryOperation { OperatorMethod: { } um } when IsUserMember(um):
                    yield return um;
                    break;
                case IConversionOperation { OperatorMethod: { } cm } when IsUserMember(cm):
                    yield return cm;
                    break;
                case IPropertyReferenceOperation pr when !IsRecord(pr.Property.ContainingType) && !IsAutoProperty(pr.Property)
                                                     && pr.Property.GetMethod is { DeclaringSyntaxReferences.Length: > 0 } g:
                    yield return g;
                    break;
                case IObjectCreationOperation { Constructor: { } c } when IsModelType(c.ContainingType):
                    if (!c.IsImplicitlyDeclared) yield return c;
                    if (Invariants.TryGetValue(c.ContainingType, out var invc) && !SymbolEqualityComparer.Default.Equals(invc, _current?.Symbol))
                        yield return invc;
                    break;
                case IFieldReferenceOperation { Field: { IsStatic: true, IsConst: false, IsReadOnly: true } f } when seenFields.Add(f):
                    if (StaticInitializer(f) is { } initOp)
                        foreach (var c in CalleesOf([initOp], seenFields)) yield return c;
                    break;
            }
        }
    }

    IOperation? StaticInitializer(IFieldSymbol f)
    {
        if (f.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not VariableDeclaratorSyntax { Initializer: { } init }) return null;
        return compilation.GetSemanticModel(init.SyntaxTree).GetOperation(init.Value);
    }

    /// <summary>Object-model expressions. Returns false to fall through to the core translator.</summary>
    bool TryObjectModel(IOperation op, Block b, out string term)
    {
        term = "";
        // Compile-time constants (const fields, folded arithmetic): use the value.
        if (op.ConstantValue.HasValue && op is not ILiteralOperation && Underlying(op.Type) is { } ct
            && ct.SpecialType is SpecialType.System_Int32 or SpecialType.System_Int64 or SpecialType.System_UInt32
                or SpecialType.System_UInt64 or SpecialType.System_Boolean && op.ConstantValue.Value is not null)
        {
            term = Num(op.ConstantValue.Value, ct, op);
            return true;
        }
        switch (op)
        {
            case IInstanceReferenceOperation:
                if (_current.IsCtor) throw new TranslationException("Using 'this' as a value inside a constructor is not supported", op.Syntax.GetLocation());
                term = "self";
                return true;

            case IFieldReferenceOperation { Field: { IsStatic: true } f } fr:
                if (!f.IsReadOnly) throw new TranslationException($"Mutable static field '{f.Name}' is outside the pure subset", fr.Syntax.GetLocation());
                var init = StaticInitializer(f) ?? throw new TranslationException($"Static readonly field '{f.Name}' has no simple initializer", fr.Syntax.GetLocation());
                term = Expr(init, b);
                return true;

            case IFieldReferenceOperation { Field: var f, Instance: { } inst } fr when IsModelType(f.ContainingType) || IsModelType(inst.Type):
                term = inst is IInstanceReferenceOperation && _current.IsCtor ? $"{CtorLocal(f)}" : $"{Expr(inst, b)}.{FieldName(f)}";
                return true;

            case IPropertyReferenceOperation { Property: var p } pr when !IsRecord(p.ContainingType):
            {
                if (IsAutoProperty(p))
                {
                    var bf = p.ContainingType.GetMembers().OfType<IFieldSymbol>().First(x => SymbolEqualityComparer.Default.Equals(x.AssociatedSymbol, p));
                    if (bf.IsStatic) throw new TranslationException($"Static auto-property '{p.Name}' is outside the pure subset", pr.Syntax.GetLocation());
                    term = pr.Instance is IInstanceReferenceOperation && _current.IsCtor ? $"{CtorLocal(bf)}" : $"{Expr(pr.Instance!, b)}.{FieldName(bf)}";
                    return true;
                }
                var getter = p.GetMethod ?? throw new TranslationException($"Property '{p.Name}' has no getter", pr.Syntax.GetLocation());
                term = CallDef(getter, pr.Instance is null ? [] : [Expr(pr.Instance, b)], pr, b);
                return true;
            }

            case IObjectCreationOperation { Constructor: { } ctor } oc when IsModelType(oc.Type):
                NoteType(oc.Type!, oc.Syntax.GetLocation());
                if (ctor.IsImplicitlyDeclared) term = $"(default : {TypeName((INamedTypeSymbol)oc.Type!)})";
                else
                {
                    if (oc.Initializer is not null) throw new TranslationException("Object initializers are not supported", oc.Syntax.GetLocation());
                    term = CallDef(ctor, ArgumentValues(oc.Arguments, b), oc, b);
                }
                CheckInvariantAt(term, oc.Type!, oc, b);
                return true;

            case IWithOperation w when IsModelType(w.Type):
            {
                // `x with { P = v }` on an immutable value type: copy, replacing the backing fields of auto-properties.
                NoteType(w.Type!, w.Syntax.GetLocation());
                var src = Expr(w.Operand, b);
                var sets = new List<string>();
                foreach (var winit in (w.Initializer?.Initializers ?? []))
                {
                    if (winit is not ISimpleAssignmentOperation a) throw new TranslationException("Unsupported with-initializer", winit.Syntax.GetLocation());
                    var field = a.Target switch
                    {
                        IFieldReferenceOperation fr => fr.Field,
                        IPropertyReferenceOperation { Property: var p } when IsAutoProperty(p) =>
                            p.ContainingType.GetMembers().OfType<IFieldSymbol>().First(x => SymbolEqualityComparer.Default.Equals(x.AssociatedSymbol, p)),
                        _ => throw new TranslationException("'with' on a property with a custom accessor is not supported yet", winit.Syntax.GetLocation()),
                    };
                    sets.Add($"{FieldName(field)} := {Expr(a.Value, b)}");
                }
                term = sets.Count == 0 ? src : $"{{ {src} with {string.Join(", ", sets)} }}";
                CheckInvariantAt(term, w.Type!, w, b);
                return true;
            }

            case IDefaultValueOperation dv when dv.Type is { } dt:
                term = $"(default : {LeanType(dt, dv.Syntax.GetLocation())})";
                return true;

            case IBinaryOperation { OperatorMethod: { } om } bo when IsUserMember(om):
                term = CallDef(om, [Expr(bo.LeftOperand, b), Expr(bo.RightOperand, b)], bo, b);
                return true;
            case IUnaryOperation { OperatorMethod: { } um } uo when IsUserMember(um):
                term = CallDef(um, [Expr(uo.Operand, b)], uo, b);
                return true;
            case IConversionOperation { OperatorMethod: { } cm } co when IsUserMember(cm):
                term = CallDef(cm, [Expr(co.Operand, b)], co, b);
                return true;

            case IThrowOperation th:
            {
                var site = NewSite("thrown", $"throws {th.Exception?.Type?.Name ?? "an exception"} (intentional)", th);
                b.Add($"let _ ← (fault .thrown {site.Id} : Result Unit)");
                term = "default";
                return true;
            }
        }
        return false;
    }

    /// <summary>Call a translated def: method, getter, operator or constructor.</summary>
    string CallDef(IMethodSymbol target, List<string> args, IOperation at, Block b)
    {
        target = target.OriginalDefinition;
        if ((target.IsVirtual || target.IsAbstract || target.IsOverride) && !target.ContainingType.IsSealed && target.ContainingType.TypeKind != TypeKind.Struct)
            throw new TranslationException($"Call to virtual '{target.Name}' needs dynamic dispatch (not supported yet)", at.Syntax.GetLocation());
        var name = target.MethodKind == MethodKind.Constructor ? CtorName(target) : LeanName(target);
        var call = args.Count == 0 ? name : $"{name} {string.Join(" ", args)}";
        var t = Temp();
        _current.Callees.Add(target);
        if (SymbolEqualityComparer.Default.Equals(target, _current.Symbol)) _current.IsRecursive = true;
        var hasRequires = _info.TryGetValue(target, out var ti) ? ti.RequiresDef is not null : HasRequires(target);
        if (hasRequires)
        {
            var site = NewSite("precondition", $"Precondition of '{target.Name}' may not hold at this call", at);
            b.Add($"let {t} ← callWithPre ({name}.requires {string.Join(" ", args)}) {site.Id} (fun _ => {call})");
        }
        else b.Add($"let {t} ← {call}");
        return t;
    }

    /// <summary>Object-model statements. Returns false to fall through to the core translator.</summary>
    bool TryObjectModelStmt(IOperation s, List<IOperation> rest, Block b)
    {
        switch (s)
        {
            case IThrowOperation or IExpressionStatementOperation { Operation: IThrowOperation }:
            {
                var th = s as IThrowOperation ?? (IThrowOperation)((IExpressionStatementOperation)s).Operation;
                var site = NewSite("thrown", $"throws {th.Exception?.Type?.Name ?? "an exception"} (intentional)", th);
                b.Add($"fault .thrown {site.Id}");
                return true;
            }
            case IReturnOperation { ReturnedValue: null }:
                b.Add(_current.EndTerm ?? throw new TranslationException("'return;' in a non-void method", s.Syntax.GetLocation()));
                return true;
            case IExpressionStatementOperation { Operation: ISimpleAssignmentOperation { Target: IFieldReferenceOperation { Instance: IInstanceReferenceOperation, Field: var f } } a } when _current.IsCtor:
                b.Add($"let {CtorLocal(f)} := {Expr(a.Value, b)}");
                Stmts(rest, b);
                return true;
            case IExpressionStatementOperation { Operation: ISimpleAssignmentOperation { Target: IPropertyReferenceOperation { Instance: IInstanceReferenceOperation, Property: var p } } a } when _current.IsCtor && IsAutoProperty(p):
            {
                var bf = p.ContainingType.GetMembers().OfType<IFieldSymbol>().First(x => SymbolEqualityComparer.Default.Equals(x.AssociatedSymbol, p));
                b.Add($"let {CtorLocal(bf)} := {Expr(a.Value, b)}");
                Stmts(rest, b);
                return true;
            }
            case IExpressionStatementOperation { Operation: IInvocationOperation inv }:
                Expr(inv, b); // binds the (unit) result
                Stmts(rest, b);
                return true;
            case IEmptyOperation:
                Stmts(rest, b);
                return true;
        }
        return false;
    }
}
