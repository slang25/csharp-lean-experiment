using System;
using LeanVerify;

namespace Samples;

public readonly record struct Split(decimal First, decimal Second, decimal Third);

public static class Billing
{
    // Bug: every part is the rounded third, so a cent can go missing (10.00 → 3.33 × 3 = 9.99).
    [LeanVerify]
    [Ensures(nameof(PartsAddUp))]
    public static Split SplitThreeWaysNaive(decimal total)
    {
        Contract.Requires(0m <= total && total <= 1_000_000_000m);
        Contract.Requires(Math.Round(total, 2) == total);
        var share = Math.Round(total / 3, 2);
        return new Split(share, share, share);
    }

    static bool PartsAddUp(decimal total, Split s) => s.First + s.Second + s.Third == total;

    // Bug: no guard for an empty basket, so this divides by zero.
    [LeanVerify]
    public static decimal AveragePerOrder(decimal totalSpend, int orders)
    {
        Contract.Requires(0m <= totalSpend && totalSpend <= 1_000_000_000m);
        return totalSpend / orders;
    }

    // Banker's rounding surprise: Math.Round defaults to ToEven, so 0.125 rounds *down* to 0.12.
    [LeanVerify]
    [Ensures(nameof(HalfCentRoundsUp))]
    public static decimal ToCents(decimal amount)
    {
        Contract.Requires(0m <= amount && amount <= 1_000_000m);
        return Math.Round(amount, 2);
    }

    static bool HalfCentRoundsUp(decimal amount, decimal result) => result - amount > -0.005m;

    // No upper bound on the price: price * 1.2 can overflow decimal (OverflowException).
    [LeanVerify]
    public static decimal AddVat(decimal net)
    {
        Contract.Requires(net >= 0m);
        Contract.Requires(Math.Round(net, 2) == net);
        return net * 1.20m;
    }

    // (int) of a large amount throws OverflowException.
    [LeanVerify]
    public static int WholePounds(decimal amount)
    {
        Contract.Requires(amount >= 0m);
        return (int)amount;
    }
}
