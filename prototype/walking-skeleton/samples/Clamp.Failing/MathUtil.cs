using LeanVerify;

namespace Samples;

public static class MathUtil
{
    // Bug: forgot to clamp the top, so x > hi returns x.  → InRange fails.
    [LeanVerify]
    [Ensures(nameof(InRange))]
    [Ensures(nameof(IdentityWhenInRange))]
    public static int Clamp(int x, int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        if (x < lo) return lo;
        if (x > hi) return x;
        return x;
    }

    // Bug: x > hi returns lo. InRange and IdentityWhenInRange both still hold (lo IS in range),
    // so those two contracts are too weak to catch it. Only AtTopWhenAbove fails.
    [LeanVerify]
    [Ensures(nameof(InRange))]
    [Ensures(nameof(IdentityWhenInRange))]
    [Ensures(nameof(AtTopWhenAbove))]
    public static int ClampSwapped(int x, int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        if (x < lo) return lo;
        if (x > hi) return lo;
        return x;
    }

    static bool InRange(int x, int lo, int hi, int result) => lo <= result && result <= hi;

    static bool IdentityWhenInRange(int x, int lo, int hi, int result) =>
        !(lo <= x && x <= hi) || result == x;

    static bool AtTopWhenAbove(int x, int lo, int hi, int result) => x <= hi || result == hi;

    // Missing precondition: with lo > hi the result can't be in range.
    [LeanVerify]
    [Ensures(nameof(InRange))]
    public static int ClampNoRequires(int x, int lo, int hi) => x < lo ? lo : (x > hi ? hi : x);

    // Faithful semantics: int.MaxValue + 1 wraps, so this "obvious" fact is false.
    [LeanVerify]
    [Ensures(nameof(Grows))]
    public static int Increment(int x) => x + 1;

    static bool Grows(int x, int result) => result > x;
}
