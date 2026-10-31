using LeanVerify;

namespace Samples;

public static class MathUtil
{
    // Loops are outside the walking-skeleton subset → LV0002 at the loop.
    [LeanVerify]
    public static int SumTo(int n)
    {
        var total = 0;
        for (var i = 1; i <= n; i++) total += i;
        return total;
    }
}
