using LeanVerify;

namespace Samples;

public static class Shapes
{
    // The classic binary-search bug: lo + hi wraps for large inputs, so the result can be negative.
    [LeanVerify]
    [Ensures(nameof(Between))]
    public static int MidNaive(int lo, int hi)
    {
        Contract.Requires(0 <= lo && lo <= hi);
        return (lo + hi) / 2;
    }

    static bool Between(int lo, int hi, int result) => lo <= result && result <= hi;

    // Guards against zero, but .NET still throws OverflowException for int.MinValue / -1.
    [LeanVerify]
    public static int SafeDiv(int a, int b) => b == 0 ? 0 : a / b;

    // Non-exhaustive switch: x == 0 throws SwitchExpressionException.
    [LeanVerify]
    public static int SignNoZero(int x) => x switch
    {
        < 0 => -1,
        > 0 => 1,
    };

    // Precondition too weak for checked addition.
    [LeanVerify]
    public static int AddChecked(int a, int b)
    {
        Contract.Requires(a >= 0 && b >= 0);
        return checked(a + b);
    }

    // True, but not inductive: the induction hypothesis "SumTo(n-1) >= 0" can't rule out overflow.
    [LeanVerify]
    [Ensures(nameof(NonNegative))]
    public static int SumTo(int n)
    {
        Contract.Requires(0 <= n && n <= 1000);
        Contract.Decreases(n);
        return n == 0 ? 0 : n + SumTo(n - 1);
    }

    static bool NonNegative(int n, int result) => result >= 0;

    // No precondition: for negative n the measure doesn't decrease.
    [LeanVerify]
    public static int CountDown(int n)
    {
        Contract.Decreases(n);
        return n == 0 ? 0 : CountDown(n - 1);
    }

    // Calls Mid without establishing its precondition (b may be < a).
    [LeanVerify]
    public static int MidOf(int a, int b) => Mid(a, b);

    static int Mid(int lo, int hi)
    {
        Contract.Requires(0 <= lo && lo <= hi);
        return lo + (hi - lo) / 2;
    }
}
