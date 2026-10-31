using LeanVerify;

namespace Samples;

public static class MathUtil
{
    [LeanVerify]
    [Ensures(nameof(InRange))]
    [Ensures(nameof(IdentityWhenInRange))]
    public static int Clamp(int x, int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        if (x < lo) return lo;
        if (x > hi) return hi;
        return x;
    }

    static bool InRange(int x, int lo, int hi, int result) => lo <= result && result <= hi;

    static bool IdentityWhenInRange(int x, int lo, int hi, int result) =>
        !(lo <= x && x <= hi) || result == x;

    // Calls another verified method; the proof unfolds the callee.
    [LeanVerify]
    [Ensures(nameof(IsPercent))]
    public static int ClampPercent(int x) => Clamp(x, 0, 100);

    static bool IsPercent(int x, int result) => 0 <= result && result <= 100;
}
