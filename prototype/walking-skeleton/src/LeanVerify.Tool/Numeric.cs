// PROTOTYPE (phase 4) — integer arithmetic at every width (int, long, uint, ulong; enums as their
// underlying type): bitwise ops, shifts, conversions, checked/unchecked, Math.Abs/Min/Max/Sign.
// Strict mode (`StrictOverflow`) additionally makes *unchecked* arithmetic that wraps a fault site of
// kind `wrap`: not an exception in C#, but almost always a bug in date/money code. It's opt-in, and
// for bug-hunting only.
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Operations;

namespace LeanVerify.Tool;

sealed partial class Translator
{
    public bool StrictOverflow { get; init; }

    static ITypeSymbol? Underlying(ITypeSymbol? t) => t is INamedTypeSymbol { TypeKind: TypeKind.Enum, EnumUnderlyingType: { } u } ? u : t;

    static string? IntPrefix(ITypeSymbol? t) => Underlying(t)?.SpecialType switch
    {
        SpecialType.System_Int32 => "I32",
        SpecialType.System_Int64 => "I64",
        SpecialType.System_UInt32 => "U32",
        SpecialType.System_UInt64 => "U64",
        SpecialType.System_Int16 => "I16",
        SpecialType.System_UInt16 => "U16",
        SpecialType.System_SByte => "I8",
        SpecialType.System_Byte => "U8",
        _ => null,
    };

    static bool IsSigned(string pfx) => pfx[0] == 'I';
    static string LeanIntType(string pfx) => pfx switch
    {
        "I32" => "Int32", "I64" => "Int64", "U32" => "UInt32", "U64" => "UInt64",
        "I16" => "Int16", "U16" => "UInt16", "I8" => "Int8", _ => "UInt8",
    };
    static int Width(string pfx) => int.Parse(pfx[1..]);

    /// <summary>The exact mathematical value of an integer term, as a Lean `Int`.</summary>
    static string ToInt(string pfx, string term) => IsSigned(pfx) ? $"{term}.toInt" : $"({term}.toNat : Int)";

    static bool IsIntMath(IMethodSymbol m) =>
        m.ContainingType.ToDisplayString() == "System.Math"
        && m.Name is "Abs" or "Min" or "Max" or "Sign"
        && m.Parameters.Length > 0 && IntPrefix(m.Parameters[0].Type) is not null;

    bool TryNumeric(IOperation op, Block b, out string term)
    {
        term = "";
        switch (op)
        {
            case IConversionOperation { OperatorMethod: null } c when IntPrefix(c.Type) is { } to && IntPrefix(c.Operand.Type) is { } from:
            {
                var x = Expr(c.Operand, b);
                if (to == from) { term = x; return true; }
                var v = ToInt(from, x);
                var widening = IsWidening(from, to);
                if (widening) { term = $"({LeanIntType(to)}.ofInt {v})"; return true; }
                if (c.IsChecked)
                {
                    var t = Temp();
                    var site = NewSite("overflow", $"checked conversion to {LeanIntType(to)} may overflow (OverflowException)", c);
                    b.Add($"let {t} ← {to}.ofIntChecked {v} {site.Id}");
                    term = t;
                    return true;
                }
                if (StrictOverflow)
                {
                    var t = Temp();
                    var site = NewSite("wrap", $"narrowing cast to {Underlying(c.Type)!.ToDisplayString()} may silently truncate", c);
                    b.Add($"let {t} ← {to}.ofIntWrapChecked {v} {site.Id}");
                    term = t;
                    return true;
                }
                term = $"({LeanIntType(to)}.ofInt {v})";
                return true;
            }

            case IUnaryOperation { OperatorMethod: null } u when IntPrefix(u.Type) is { } p:
            {
                var x = Expr(u.Operand, b);
                switch (u.OperatorKind)
                {
                    case UnaryOperatorKind.Plus: term = x; return true;
                    case UnaryOperatorKind.BitwiseNegation: term = $"(~~~{x})"; return true;
                    case UnaryOperatorKind.Minus when IsSigned(p) && (u.IsChecked || StrictOverflow):
                    {
                        var t = Temp();
                        var kind = u.IsChecked ? "overflow" : "wrap";
                        var site = NewSite(kind, u.IsChecked ? "checked negation may overflow (OverflowException)" : "negating MinValue silently wraps", u);
                        b.Add($"let {t} ← {p}.{(u.IsChecked ? "checkedNeg" : "wrapNeg")} {x} {site.Id}");
                        term = t;
                        return true;
                    }
                    case UnaryOperatorKind.Minus: term = $"(-{x})"; return true;
                }
                return false;
            }

            case IBinaryOperation { OperatorMethod: null } bin when IntPrefix(bin.LeftOperand.Type) is { } p
                                                               && IntPrefix(bin.Type) is not null or null:
            {
                if (IntPrefix(bin.RightOperand.Type) is null) return false;
                var (l, r) = (Expr(bin.LeftOperand, b), Expr(bin.RightOperand, b));
                string Fault(string fn, string kind, string what, params string[] extraKinds)
                {
                    var t = Temp();
                    var site = NewSite(kind, what, bin);
                    foreach (var k in extraKinds)
                        _current.Sites.Add(site with { FaultKind = k, Description = k == "overflow" ? $"'{Sym(bin)}' may overflow on MinValue {Sym(bin)} -1 (OverflowException)" : what });
                    b.Add($"let {t} ← {p}.{fn} {l} {r} {site.Id}");
                    return t;
                }
                string Arith(string op, string fn)
                {
                    if (bin.IsChecked) return Fault("checked" + fn, "overflow", $"checked '{op}' may overflow (OverflowException)");
                    if (StrictOverflow) return Fault("wrap" + fn, "wrap", $"'{op}' may silently overflow (wraps around)");
                    return $"({l} {op} {r})";
                }
                // Static discharge: dividing by a non-zero constant other than -1 can't throw, so no site at all.
                var divisor = bin.RightOperand.ConstantValue is { HasValue: true, Value: { } dvv } ? Convert.ToDecimal(dvv) : (decimal?)null;
                var safeDivisor = divisor is { } dv0 && dv0 != 0 && dv0 != -1;
                var shiftCount = p == "I32" ? r : $"({LeanIntType(p)}.ofInt {ToInt(IntPrefix(bin.RightOperand.Type)!, r)})";
                term = bin.OperatorKind switch
                {
                    BinaryOperatorKind.Add => Arith("+", "Add"),
                    BinaryOperatorKind.Subtract => Arith("-", "Sub"),
                    BinaryOperatorKind.Multiply => Arith("*", "Mul"),
                    BinaryOperatorKind.Divide when safeDivisor => $"({l} / {r})",
                    BinaryOperatorKind.Remainder when safeDivisor => $"({l} % {r})",
                    BinaryOperatorKind.Divide => IsSigned(p)
                        ? Fault("div", "divideByZero", "'/' may divide by zero (DivideByZeroException)", "overflow")
                        : Fault("div", "divideByZero", "'/' may divide by zero (DivideByZeroException)"),
                    BinaryOperatorKind.Remainder => IsSigned(p)
                        ? Fault("rem", "divideByZero", "'%' may divide by zero (DivideByZeroException)", "overflow")
                        : Fault("rem", "divideByZero", "'%' may divide by zero (DivideByZeroException)"),
                    BinaryOperatorKind.And => $"({l} &&& {r})",
                    BinaryOperatorKind.Or => $"({l} ||| {r})",
                    BinaryOperatorKind.ExclusiveOr => $"({l} ^^^ {r})",
                    BinaryOperatorKind.LeftShift => $"({l} <<< {shiftCount})",
                    BinaryOperatorKind.RightShift => $"({l} >>> {shiftCount})",
                    BinaryOperatorKind.LessThan => $"(decide ({l} < {r}))",
                    BinaryOperatorKind.LessThanOrEqual => $"(decide ({l} ≤ {r}))",
                    BinaryOperatorKind.GreaterThan => $"(decide ({l} > {r}))",
                    BinaryOperatorKind.GreaterThanOrEqual => $"(decide ({l} ≥ {r}))",
                    BinaryOperatorKind.Equals => $"(decide ({l} = {r}))",
                    BinaryOperatorKind.NotEquals => $"(decide ({l} ≠ {r}))",
                    _ => throw new TranslationException($"Operator '{bin.OperatorKind}' on integers is not supported yet", bin.Syntax.GetLocation()),
                };
                return true;
            }

            case IInvocationOperation inv when IsIntMath(inv.TargetMethod):
            {
                var p = IntPrefix(inv.TargetMethod.Parameters[0].Type)!;
                var args = inv.Arguments.OrderBy(a => a.Parameter?.Ordinal ?? 0).Select(a => Expr(a.Value, b)).ToList();
                switch (inv.TargetMethod.Name)
                {
                    case "Abs" when IsSigned(p):
                    {
                        var t = Temp();
                        var site = NewSite("overflow", "Math.Abs throws OverflowException on MinValue", inv);
                        b.Add($"let {t} ← {p}.abs {args[0]} {site.Id}");
                        term = t;
                        return true;
                    }
                    case "Abs": term = args[0]; return true;
                    case "Min": term = $"(if decide ({args[0]} ≤ {args[1]}) then {args[0]} else {args[1]})"; return true;
                    case "Max": term = $"(if decide ({args[0]} ≥ {args[1]}) then {args[0]} else {args[1]})"; return true;
                    case "Sign": term = $"(if decide ({args[0]} < 0) then (-1 : Int32) else if decide ({args[0]} = 0) then (0 : Int32) else (1 : Int32))"; return true;
                }
                return false;
            }
        }
        return false;
    }

    static string Sym(IBinaryOperation b) => b.OperatorKind == BinaryOperatorKind.Divide ? "/" : "%";

    /// <summary>Every value of `from` is representable in `to` (so the conversion is exact).</summary>
    static bool IsWidening(string from, string to) =>
        IsSigned(from) == IsSigned(to) ? Width(to) >= Width(from)
        : !IsSigned(from) && IsSigned(to) && Width(to) > Width(from);
}
