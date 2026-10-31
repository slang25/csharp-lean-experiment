using System;
using LeanVerify;

namespace Samples;

public readonly record struct Split(decimal First, decimal Second, decimal Third);

public static class Billing
{
    // Rounding to cents: the result is whole cents and within half a cent of the input.
    [LeanVerify]
    [Ensures(nameof(IsWholeCents))]
    [Ensures(nameof(WithinHalfCent))]
    public static decimal ToCents(decimal amount) => Math.Round(amount, 2, MidpointRounding.ToEven);

    static bool IsWholeCents(decimal amount, decimal result) => Math.Round(result, 2) == result;
    static bool WithinHalfCent(decimal amount, decimal result) => result - amount <= 0.005m && amount - result <= 0.005m;

    // Tiered shipping fee: never negative, never above the top tier, free from 100.
    [LeanVerify]
    [Ensures(nameof(FeeIsSane))]
    public static decimal ShippingFee(decimal orderTotal) => orderTotal switch
    {
        >= 100m => 0m,
        >= 50m => 4.99m,
        _ => 9.99m,
    };

    static bool FeeIsSane(decimal orderTotal, decimal fee) =>
        fee >= 0m && fee <= 9.99m && (orderTotal < 100m || fee == 0m);

    // Never throws for any realistic amounts: the sum of two invoice lines.
    [LeanVerify]
    [Ensures(nameof(IsSum))]
    public static decimal AddLines(decimal a, decimal b)
    {
        Contract.Requires(-1_000_000_000_000m <= a && a <= 1_000_000_000_000m);
        Contract.Requires(-1_000_000_000_000m <= b && b <= 1_000_000_000_000m);
        Contract.Requires(Math.Round(a, 2) == a && Math.Round(b, 2) == b);
        return a + b;
    }

    static bool IsSum(decimal a, decimal b, decimal result) => result - a == b;

    // A refund is capped at what was paid.
    [LeanVerify]
    [Ensures(nameof(RefundIsCapped))]
    public static decimal Refund(decimal requested, decimal paid) => Math.Max(0m, Math.Min(requested, paid));

    static bool RefundIsCapped(decimal requested, decimal paid, decimal result) =>
        result >= 0m && result <= requested || result == 0m;

    // Adding 20% VAT to a whole-cents net amount, rounded to cents: never throws, never below net.
    [LeanVerify]
    [Ensures(nameof(GrossIsSane))]
    public static decimal AddVat(decimal net)
    {
        Contract.Requires(0m <= net && net <= 1_000_000_000m);
        Contract.Requires(Math.Round(net, 2) == net);
        return Math.Round(net * 1.20m, 2, MidpointRounding.AwayFromZero);
    }

    static bool GrossIsSane(decimal net, decimal gross) => gross >= net && Math.Round(gross, 2) == gross;

    // Splitting a bill three ways: whole cents, and the parts always add back up to the total.
    [LeanVerify]
    [Ensures(nameof(PartsAddUp))]
    [Ensures(nameof(PartsAreCents))]
    public static Split SplitThreeWays(decimal total)
    {
        Contract.Requires(0m <= total && total <= 1_000_000_000m);
        Contract.Requires(Math.Round(total, 2) == total);
        var share = Math.Round(total / 3, 2, MidpointRounding.ToEven);
        return new Split(share, share, total - share - share);
    }

    static bool PartsAddUp(decimal total, Split s) => s.First + s.Second + s.Third == total;
    static bool PartsAreCents(decimal total, Split s) =>
        Math.Round(s.First, 2) == s.First && Math.Round(s.Second, 2) == s.Second && Math.Round(s.Third, 2) == s.Third;

    // Average spend per order: never divides by zero, because there is at least one order.
    [LeanVerify]
    public static decimal AveragePerOrder(decimal totalSpend, int orders)
    {
        Contract.Requires(orders >= 1);
        Contract.Requires(0m <= totalSpend && totalSpend <= 1_000_000_000m);
        return Math.Round(totalSpend / orders, 2);
    }
}
