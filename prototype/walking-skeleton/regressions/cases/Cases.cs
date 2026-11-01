// Soundness regressions from the first PR review. `check.sh` asserts what `--hunt` reports for each.
using System;

namespace Regressions;

public sealed class Box
{
    public readonly int V;
    public Box(int v) { V = v; }
}

public readonly record struct BoxHolder(Box B);
public readonly record struct Pos(int X);
public readonly record struct Ordered(int A, int B);

public sealed class Pair
{
    public readonly int A;
    public readonly int B;
    public Pair(int a, int b) { A = a; B = b; }
}

// `end` is a Lean keyword.
public readonly struct Span
{
    public readonly int end;
    public Span(int end) { this.end = end; }
}

public static class Cases
{
    static int Stop() { throw new InvalidOperationException(); }
    static decimal StopDec() { throw new InvalidOperationException(); }
    static int Sub(int a, int b) => a - b;

    // C# evaluates named arguments in source order: each division runs before the throw, so d = 0 faults.
    public static int NamedMathMin(int d) => Math.Min(val2: 1 / d, val1: Stop());
    public static decimal NamedDecimalMin(decimal d) => Math.Min(val2: 1m / d, val1: StopDec());
    public static int NamedCall(int d) => Sub(b: 1 / d, a: Stop());
    public static Pair NamedCtor(int d) => new Pair(b: 1 / d, a: Stop());
    public static Ordered NamedRecord(int d) => new Ordered(B: 1 / d, A: Stop());

    // Named record arguments bind by name: A is 1 here, so this never divides by zero.
    public static int NamedRecordBindsByName() => 1 / new Ordered(B: 0, A: 1).A;

    // Separately allocated Boxes are unequal in C#, so this divides by d, which can be zero.
    public static int ReferenceFieldEquality(int d) =>
        new BoxHolder(new Box(1)) == new BoxHolder(new Box(1)) ? 1 : 1 / d;

    // Pos has an invariant X >= 0 (see ../spec): translated code must not be able to break it.
    public static Pos MakeBadPos() => new Pos(-1);
    public static Pos WithBadPos(Pos p) => p with { X = -1 };
    public static Pos MakeGoodPos() => new Pos(1);

    /// <summary>Never throws <see cref="DivideByZeroException"/>, claims this summary.</summary>
    public static int MentionedNotDocumented(int d) => 1 / d;

    /// <summary>Divides.</summary>
    /// <exception cref="DivideByZeroException">When <paramref name="d"/> is zero.</exception>
    public static int ReallyDocumented(int d) => 1 / d;

    public static int KeywordField() => new Span(1).end;

    // An out-of-range MidpointRounding throws in .NET, so it must be rejected, not crash the tool.
    public static decimal BadRoundingMode(decimal a) => Math.Round(a, 2, (MidpointRounding)5);

    public static short AbsShort(short x) => Math.Abs(x);
    public static sbyte AbsSbyte(sbyte x) => Math.Abs(x);
    public static short AbsShortGuarded(short x) => x > 0 ? Math.Abs(x) : (short)0;
    public static sbyte AbsSbyteGuarded(sbyte x) => x > 0 ? Math.Abs(x) : (sbyte)0;
}
