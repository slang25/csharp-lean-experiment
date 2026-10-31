using LeanVerify;

namespace Samples;

public readonly record struct Point(int X, int Y);

public static class Shapes
{
    // Division: proven never to divide by zero or hit int.MinValue / -1, and to stay in bounds.
    [LeanVerify]
    [Ensures(nameof(Between))]
    public static int Mid(int lo, int hi)
    {
        Contract.Requires(0 <= lo && lo <= hi);
        return lo + (hi - lo) / 2;
    }

    static bool Between(int lo, int hi, int result) => lo <= result && result <= hi;

    // checked arithmetic: the precondition rules out OverflowException.
    [LeanVerify]
    public static int AddSmall(int a, int b)
    {
        Contract.Requires(-1000 <= a && a <= 1000);
        Contract.Requires(-1000 <= b && b <= 1000);
        return checked(a + b);
    }

    // Switch expression with relational patterns.
    [LeanVerify]
    [Ensures(nameof(IsSign))]
    public static int Sign(int x) => x switch
    {
        < 0 => -1,
        0 => 0,
        _ => 1,
    };

    static bool IsSign(int x, int result) => result >= -1 && result <= 1 && (x == 0) == (result == 0);

    // Recursion: termination from Decreases, postcondition by functional induction.
    [LeanVerify]
    [Ensures(nameof(SumBound))]
    public static int SumTo(int n)
    {
        Contract.Requires(0 <= n && n <= 1000);
        Contract.Decreases(n);
        return n == 0 ? 0 : n + SumTo(n - 1);
    }

    static bool SumBound(int n, int result) => 0 <= result && result <= n * 1000;

    // Records: `with` and value equality.
    [LeanVerify]
    [Ensures(nameof(SameRow))]
    [Ensures(nameof(ZeroMoveIsIdentity))]
    public static Point MoveRight(Point p, int dx) => p with { X = p.X + dx };

    static bool SameRow(Point p, int dx, Point result) => result.Y == p.Y;
    static bool ZeroMoveIsIdentity(Point p, int dx, Point result) => dx != 0 || result == p;

    // A caller: must establish Mid's precondition at the call.
    [LeanVerify]
    [Ensures(nameof(CentreInside))]
    public static Point Centre(Point a, Point b)
    {
        Contract.Requires(0 <= a.X && a.X <= b.X);
        Contract.Requires(0 <= a.Y && a.Y <= b.Y);
        return new Point(Mid(a.X, b.X), Mid(a.Y, b.Y));
    }

    static bool CentreInside(Point a, Point b, Point result) =>
        a.X <= result.X && result.X <= b.X && a.Y <= result.Y && result.Y <= b.Y;
}
