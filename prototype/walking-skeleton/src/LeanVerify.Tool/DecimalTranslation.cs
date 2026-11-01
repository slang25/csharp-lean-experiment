// PROTOTYPE (walking skeleton, phase 3) — `decimal` support.
// decimal ↦ `Dec` (LeanVerify/Decimal.lean): a faithful model checked bit-for-bit against .NET.
// C# compares decimals by *value*, so `==`/`<` translate via `Dec.units` (an exact Int), never via
// structural equality on the representation (`1.0m` and `1.00m` differ in scale but are `==`).
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Operations;

namespace LeanVerify.Tool;

sealed partial class Translator
{
    static bool IsDecimal(ITypeSymbol? t) => t?.SpecialType == SpecialType.System_Decimal;

    static readonly string[] RoundingModes = ["toEven", "awayFromZero", "toZero", "toNegativeInfinity", "toPositiveInfinity"];

    /// <summary>BCL methods with a hand-written Lean model (part of the trusted prelude).</summary>
    static bool IsIntrinsic(IMethodSymbol m)
    {
        if (IsIntMath(m)) return true;
        var type = m.ContainingType.ToDisplayString();
        return (type is "System.Math" or "decimal" or "System.Decimal")
               && m.Name is "Round" or "Truncate" or "Floor" or "Ceiling" or "Abs" or "Negate" or "Max" or "Min"
               && m.Parameters.Length > 0 && IsDecimal(m.Parameters[0].Type);
    }

    internal static string DecLiteral(decimal value)
    {
        var bits = decimal.GetBits(value);
        var mant = (System.Numerics.BigInteger)(uint)bits[0]
                   | ((System.Numerics.BigInteger)(uint)bits[1] << 32)
                   | ((System.Numerics.BigInteger)(uint)bits[2] << 64);
        var scale = (bits[3] >> 16) & 0xFF;
        // Roslyn emits a scale-0 zero via decimal.Zero / new decimal(int), so `-0m` runs as +0 (decimal research §9).
        var neg = bits[3] < 0 && !(mant.IsZero && scale == 0) ? "true" : "false";
        return $"(Dec.lit {neg} {mant} {scale})";
    }

    bool TryDecimal(IOperation op, Block b, out string term)
    {
        term = "";
        switch (op)
        {
            case ILiteralOperation { ConstantValue: { HasValue: true, Value: decimal v } }:
                term = DecLiteral(v);
                return true;
            case IConversionOperation { ConstantValue: { HasValue: true, Value: decimal cv } }:
                term = DecLiteral(cv);
                return true;
            case IConversionOperation c when IsDecimal(c.Type) && !IsDecimal(c.Operand.Type):
                // Implicit widening int/long → decimal is exact (scale 0).
                term = c.Operand.Type?.SpecialType switch
                {
                    SpecialType.System_Int32 => $"(Dec.ofInt32 {Expr(c.Operand, b)})",
                    SpecialType.System_Int64 => $"(Dec.ofInt64 {Expr(c.Operand, b)})",
                    _ => throw new TranslationException($"Conversion from '{c.Operand.Type}' to decimal is not modelled yet", c.Syntax.GetLocation()),
                };
                return true;
            case IConversionOperation c when IsDecimal(c.Operand.Type) && !IsDecimal(c.Type):
            {
                var (fn, name) = c.Type?.SpecialType switch
                {
                    SpecialType.System_Int32 => ("toInt32", "int"),
                    SpecialType.System_Int64 => ("toInt64", "long"),
                    _ => throw new TranslationException($"Conversion from decimal to '{c.Type}' is not modelled yet", c.Syntax.GetLocation()),
                };
                var d = Expr(c.Operand, b);
                var t = Temp();
                var site = NewSite("overflow", $"({name}) conversion of a decimal may overflow (OverflowException)", c);
                b.Add($"let {t} ← D.{fn} {d} {site.Id}");
                term = t;
                return true;
            }
            case IUnaryOperation { OperatorKind: UnaryOperatorKind.Minus } u when IsDecimal(u.Operand.Type):
                term = $"(Dec.negate {Expr(u.Operand, b)})";
                return true;
            case IUnaryOperation { OperatorKind: UnaryOperatorKind.Plus } u when IsDecimal(u.Operand.Type):
                term = Expr(u.Operand, b);
                return true;
            case IBinaryOperation bin when IsDecimal(bin.LeftOperand.Type) && IsDecimal(bin.RightOperand.Type):
                term = DecimalBinary(bin, b);
                return true;
            case IInvocationOperation inv when IsIntrinsic(inv.TargetMethod) && !IsIntMath(inv.TargetMethod):
                term = DecimalIntrinsic(inv, b);
                return true;
        }
        return false;
    }

    string DecimalBinary(IBinaryOperation bin, Block b)
    {
        var (l, r) = (Expr(bin.LeftOperand, b), Expr(bin.RightOperand, b));
        string Op(string fn, string what, params string[] kinds)
        {
            var t = Temp();
            var site = NewSite(kinds[0], $"decimal '{what}' may throw ({Exception(kinds[0], what)})", bin);
            foreach (var k in kinds.Skip(1))
                _current.Sites.Add(site with { FaultKind = k, Description = $"decimal '{what}' may throw ({Exception(k, what)})" });
            b.Add($"let {t} ← D.{fn} {l} {r} {site.Id}");
            return t;
        }
        return bin.OperatorKind switch
        {
            BinaryOperatorKind.Add => Op("add", "+", "overflow"),
            BinaryOperatorKind.Subtract => Op("sub", "-", "overflow"),
            BinaryOperatorKind.Multiply => Op("mul", "*", "overflow"),
            BinaryOperatorKind.Divide => Op("div", "/", "divideByZero", "overflow"),
            BinaryOperatorKind.Remainder => Op("rem", "%", "divideByZero", "overflow"),
            BinaryOperatorKind.LessThan => $"(decide ({l}.units < {r}.units))",
            BinaryOperatorKind.LessThanOrEqual => $"(decide ({l}.units ≤ {r}.units))",
            BinaryOperatorKind.GreaterThan => $"(decide ({l}.units > {r}.units))",
            BinaryOperatorKind.GreaterThanOrEqual => $"(decide ({l}.units ≥ {r}.units))",
            BinaryOperatorKind.Equals => $"(decide ({l}.units = {r}.units))",
            BinaryOperatorKind.NotEquals => $"(decide ({l}.units ≠ {r}.units))",
            _ => throw new TranslationException($"decimal operator '{bin.OperatorKind}' is not supported", bin.Syntax.GetLocation()),
        };
    }

    static string Exception(string kind, string what) => kind switch
    {
        "divideByZero" => "DivideByZeroException",
        _ => "OverflowException",
    };

    string DecimalIntrinsic(IInvocationOperation inv, Block b)
    {
        var m = inv.TargetMethod;
        if (m.Name is "Max" or "Min")
        {
            var values = ArgumentValues(inv.Arguments, b);
            return $"(Dec.{m.Name.ToLowerInvariant()} {values[0]} {values[1]})";
        }
        var args = inv.Arguments.OrderBy(a => a.Parameter?.Ordinal ?? 0).ToList();
        var d = Expr(args[0].Value, b);
        switch (m.Name)
        {
            case "Round":
            {
                var decimals = 0;
                var mode = 0;
                foreach (var a in args.Skip(1))
                {
                    if (!a.Value.ConstantValue.HasValue)
                        throw new TranslationException("Math.Round's decimals and mode must be constants (a non-constant 'decimals' can throw ArgumentOutOfRangeException)", a.Syntax.GetLocation());
                    if (a.Parameter!.Type.SpecialType == SpecialType.System_Int32) decimals = (int)a.Value.ConstantValue.Value!;
                    else mode = Convert.ToInt32(a.Value.ConstantValue.Value);
                }
                if (decimals is < 0 or > 28)
                    throw new TranslationException("Math.Round decimals must be in 0..28 (otherwise ArgumentOutOfRangeException)", inv.Syntax.GetLocation());
                if (mode < 0 || mode >= RoundingModes.Length)
                    throw new TranslationException($"Math.Round mode {mode} is not a defined MidpointRounding (ArgumentException)", inv.Syntax.GetLocation());
                return $"(Dec.round {d} {decimals} .{RoundingModes[mode]})";
            }
            case "Truncate": return $"(Dec.truncate {d})";
            case "Floor": return $"(Dec.floor {d})";
            case "Ceiling": return $"(Dec.ceiling {d})";
            case "Negate": return $"(Dec.negate {d})";
            case "Abs": return $"(Dec.abs {d})";
        }
        throw new TranslationException($"'{m.ContainingType.Name}.{m.Name}' has no Lean model", inv.Syntax.GetLocation());
    }

    /// <summary>Every C# decimal is valid by construction: mantissa below 2^96, scale at most 28.</summary>
    static string ValidityHyps(IMethodSymbol m) => string.Concat(m.Parameters.SelectMany(p =>
    {
        if (IsDecimal(p.Type)) return [$" (hv_{p.Name} : {Ident(p.Name)}.scale ≤ 28 ∧ {Ident(p.Name)}.mant < 2 ^ 96)"];
        if (p.Type is INamedTypeSymbol n && IsRecord(n))
            return RecordFields(n).Where(f => IsDecimal(f.Type))
                .Select(f => $" (hv_{p.Name}_{f.Name} : {Ident(p.Name)}.{Ident(f.Name)}.scale ≤ 28 ∧ {Ident(p.Name)}.{Ident(f.Name)}.mant < 2 ^ 96)");
        return [];
    }));

    /// <summary>The model compares records field by field. That only matches .NET when every field's own equality
    /// is modelled: a plain class compares by reference, and any type can override Equals.</summary>
    void RequireFieldwiseEquality(INamedTypeSymbol type, Location at)
    {
        if (!type.IsValueType && !type.IsSealed)
            throw new TranslationException($"Equality on unsealed record '{type.Name}' also compares runtime types, which isn't modelled", at);
        if (type.GetMembers("Equals").OfType<IMethodSymbol>().Any(e => !e.IsImplicitlyDeclared && e.Parameters.Length == 1
                && SymbolEqualityComparer.Default.Equals(e.Parameters[0].Type.WithNullableAnnotation(NullableAnnotation.None), type)))
            throw new TranslationException($"Record '{type.Name}' declares its own Equals, which isn't modelled", at);
        foreach (var f in StructFields(type))
        {
            if (IsDecimal(f.Type) || IntPrefix(f.Type) is not null || f.Type.SpecialType == SpecialType.System_Boolean) continue;
            if (f.Type is INamedTypeSymbol { IsRecord: true } n && (IsRecord(n) || IsModelType(n))) { RequireFieldwiseEquality(n, at); continue; }
            throw new TranslationException($"Equality on record '{type.Name}' uses the .NET equality of field '{f.Name}' ({f.Type.ToDisplayString()}), which isn't modelled", at);
        }
    }

    /// <summary>C# record equality compares fields with their own equality, so decimal fields compare by value.</summary>
    string RecordEquality(INamedTypeSymbol type, string l, string r) =>
        StructFields(type).Any(f => IsDecimal(f.Type) || (f.Type is INamedTypeSymbol n && (IsRecord(n) || IsModelType(n))))
            ? "(" + string.Join(" && ", StructFields(type).Select(f =>
                IsDecimal(f.Type) ? $"(decide ({l}.{f.Name}.units = {r}.{f.Name}.units))"
                : f.Type is INamedTypeSymbol n && (IsRecord(n) || IsModelType(n)) ? RecordEquality(n, $"{l}.{f.Name}", $"{r}.{f.Name}")
                : $"(decide ({l}.{f.Name} = {r}.{f.Name}))")) + ")"
            : $"(decide ({l} = {r}))";
}
