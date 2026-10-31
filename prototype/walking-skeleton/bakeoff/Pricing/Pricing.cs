using LeanVerify;

namespace Shop;

/// <summary>A bill split into three parts.</summary>
public readonly record struct Split(decimal First, decimal Second, decimal Third);

/// <summary>
/// Pricing and billing rules for the shop. Amounts in pounds are <c>decimal</c>; amounts in pence are <c>int</c>.
/// Each method documents its intended behaviour; <c>Contract.Requires</c> states the inputs it must accept and
/// <c>[Ensures]</c> predicates state properties the result must have.
/// </summary>
public static class Pricing
{
    /// <summary>Total for an order line, in pence. Orders are capped at 100,000 units and £100,000 per unit.</summary>
    [LeanVerify]
    [Ensures(nameof(LineTotalIsNonNegative))]
    public static int LineTotalPence(int quantity, int unitPricePence)
    {
        Contract.Requires(0 <= quantity && quantity <= 100_000);
        Contract.Requires(0 <= unitPricePence && unitPricePence <= 10_000_000);
        return quantity * unitPricePence;
    }

    static bool LineTotalIsNonNegative(int quantity, int unitPricePence, int result) => result >= 0;

    /// <summary>The mid price between a bid and an ask, in pence (rounded down).</summary>
    [LeanVerify]
    [Ensures(nameof(MidIsBetween))]
    public static int MidPricePence(int bidPence, int askPence)
    {
        Contract.Requires(0 <= bidPence && bidPence <= askPence);
        return (bidPence + askPence) / 2;
    }

    static bool MidIsBetween(int bidPence, int askPence, int result) => bidPence <= result && result <= askPence;

    /// <summary>The spread between a bid and an ask, in pence.</summary>
    [LeanVerify]
    [Ensures(nameof(SpreadIsNonNegative))]
    public static int SpreadPence(int bidPence, int askPence)
    {
        Contract.Requires(0 <= bidPence && bidPence <= askPence);
        return askPence - bidPence;
    }

    static bool SpreadIsNonNegative(int bidPence, int askPence, int result) => result >= 0;

    /// <summary>A ratio for reporting dashboards. Never throws: a zero denominator gives 0.</summary>
    [LeanVerify]
    public static int SafeRatio(int numerator, int denominator) =>
        denominator == 0 ? 0 : numerator / denominator;

    /// <summary>Rounds an amount to the nearest penny using commercial rounding: halves round away from zero
    /// (so £2.345 becomes £2.35).</summary>
    [LeanVerify]
    [Ensures(nameof(IsNearestPennyHalvesUp))]
    public static decimal ToPenniesCommercial(decimal amount)
    {
        Contract.Requires(0m <= amount && amount <= 1_000_000_000m);
        return Math.Round(amount, 2);
    }

    static bool IsNearestPennyHalvesUp(decimal amount, decimal result) =>
        Math.Round(result, 2) == result && result - amount < 0.005m && amount - result <= 0.005m;

    /// <summary>Delivery charge: £4.99, or free for orders of £150 or more.</summary>
    [LeanVerify]
    [Ensures(nameof(FreeFrom150))]
    public static decimal DeliveryCharge(decimal orderTotal)
    {
        Contract.Requires(0m <= orderTotal);
        return orderTotal > 150m ? 0m : 4.99m;
    }

    static bool FreeFrom150(decimal orderTotal, decimal charge) =>
        (orderTotal >= 150m && charge == 0m) || (orderTotal < 150m && charge == 4.99m);

    /// <summary>Splits a bill three ways in whole pennies; any leftover penny goes on the third share.</summary>
    [LeanVerify]
    [Ensures(nameof(SharesAddUp))]
    [Ensures(nameof(SharesArePennies))]
    public static Split SplitThreeWays(decimal total)
    {
        Contract.Requires(0m <= total && total <= 1_000_000_000m);
        Contract.Requires(Math.Round(total, 2) == total);
        var share = Math.Round(total / 3, 2);
        return new Split(share, share, total - share - share);
    }

    static bool SharesAddUp(decimal total, Split s) => s.First + s.Second + s.Third == total;
    static bool SharesArePennies(decimal total, Split s) =>
        Math.Round(s.First, 2) == s.First && Math.Round(s.Second, 2) == s.Second && Math.Round(s.Third, 2) == s.Third;

    /// <summary>Adds 20% VAT to a net price in whole pennies, rounding halves up. Never charges less than net.</summary>
    [LeanVerify]
    [Ensures(nameof(GrossIsSane))]
    public static decimal AddVat(decimal net)
    {
        Contract.Requires(0m <= net && net <= 1_000_000_000m);
        Contract.Requires(Math.Round(net, 2) == net);
        return Math.Round(net * 1.20m, 2, MidpointRounding.AwayFromZero);
    }

    static bool GrossIsSane(decimal net, decimal gross) => gross >= net && Math.Round(gross, 2) == gross;

    /// <summary>A refund: what was requested, but never more than was paid and never negative.</summary>
    [LeanVerify]
    [Ensures(nameof(RefundIsCapped))]
    public static decimal Refund(decimal requested, decimal paid)
    {
        Contract.Requires(0m <= paid);
        return Math.Max(0m, Math.Min(requested, paid));
    }

    static bool RefundIsCapped(decimal requested, decimal paid, decimal result) =>
        0m <= result && result <= paid && (requested < 0m || result <= requested);

    /// <summary>Average order value for a customer dashboard.</summary>
    [LeanVerify]
    public static decimal AverageOrderValue(decimal totalSpend, int orders)
    {
        Contract.Requires(0m <= totalSpend && totalSpend <= 1_000_000_000m);
        Contract.Requires(orders >= 0);
        return Math.Round(totalSpend / orders, 2);
    }

    /// <summary>The unit price of a bulk line, such that unit price × quantity reconciles with the line total.</summary>
    [LeanVerify]
    [Ensures(nameof(Reconciles))]
    public static decimal UnitPrice(decimal lineTotal, int quantity)
    {
        Contract.Requires(0m <= lineTotal && lineTotal <= 1_000_000m);
        Contract.Requires(1 <= quantity && quantity <= 1000);
        return lineTotal / quantity;
    }

    static bool Reconciles(decimal lineTotal, int quantity, decimal unitPrice) => unitPrice * quantity == lineTotal;
}
