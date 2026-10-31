namespace Shop.Tests;

/// <summary>
/// Test-side copies of the private [Ensures] predicates in Pricing.cs, plus independent reference
/// implementations ("oracles") of the behaviour each doc comment describes.
/// </summary>
internal static class Spec
{
    // ---- [Ensures] predicates, copied verbatim from Pricing.cs ----

    public static bool LineTotalIsNonNegative(int quantity, int unitPricePence, int result) => result >= 0;

    public static bool MidIsBetween(int bidPence, int askPence, int result) => bidPence <= result && result <= askPence;

    public static bool SpreadIsNonNegative(int bidPence, int askPence, int result) => result >= 0;

    // NB: as written this predicate requires halves to round DOWN (result - amount < 0.005 is strict), which
    // contradicts the doc comment ("£2.345 becomes £2.35"). Kept verbatim; the oracle tests check the doc comment.
    public static bool IsNearestPennyHalvesUp(decimal amount, decimal result) =>
        Math.Round(result, 2) == result && result - amount < 0.005m && amount - result <= 0.005m;

    public static bool FreeFrom150(decimal orderTotal, decimal charge) =>
        (orderTotal >= 150m && charge == 0m) || (orderTotal < 150m && charge == 4.99m);

    public static bool SharesAddUp(decimal total, Split s) => s.First + s.Second + s.Third == total;

    public static bool SharesArePennies(decimal total, Split s) =>
        Math.Round(s.First, 2) == s.First && Math.Round(s.Second, 2) == s.Second && Math.Round(s.Third, 2) == s.Third;

    public static bool GrossIsSane(decimal net, decimal gross) => gross >= net && Math.Round(gross, 2) == gross;

    public static bool RefundIsCapped(decimal requested, decimal paid, decimal result) =>
        0m <= result && result <= paid && (requested < 0m || result <= requested);

    public static bool Reconciles(decimal lineTotal, int quantity, decimal unitPrice) => unitPrice * quantity == lineTotal;

    // ---- Doc-comment properties and oracles ----

    public static bool IsWholePennies(decimal amount) => Math.Round(amount, 2) == amount;

    /// <summary>Exact line total, computed in 64 bits so it cannot overflow.</summary>
    public static long ExpectedLineTotal(int quantity, int unitPricePence) => (long)quantity * unitPricePence;

    /// <summary>Exact mid (rounded down), computed in 64 bits so it cannot overflow.</summary>
    public static long ExpectedMid(int bid, int ask) => ((long)bid + ask) / 2;

    /// <summary>Commercial rounding to pennies: halves away from zero.</summary>
    public static decimal ExpectedCommercial(decimal amount) => Math.Round(amount, 2, MidpointRounding.AwayFromZero);

    /// <summary>Delivery is £4.99, free from £150 inclusive.</summary>
    public static decimal ExpectedDelivery(decimal orderTotal) => orderTotal >= 150m ? 0m : 4.99m;

    /// <summary>
    /// "Any leftover penny goes on the third share": the first two shares are equal, non-negative, and the
    /// third carries the remainder, i.e. it is 0, 1 or 2 pennies more than each of the others.
    /// </summary>
    public static bool LeftoverOnThird(Split s) =>
        s.First == s.Second && s.First >= 0m &&
        (s.Third - s.First == 0m || s.Third - s.First == 0.01m || s.Third - s.First == 0.02m);

    /// <summary>Reference split: floor(total/3) to the penny on the first two shares, remainder on the third.</summary>
    public static Split ExpectedSplit(decimal total)
    {
        long pennies = (long)(total * 100m);
        decimal share = pennies / 3 / 100m;
        return new Split(share, share, total - share - share);
    }

    /// <summary>20% VAT, rounded half-up to whole pennies.</summary>
    public static decimal ExpectedGross(decimal net) => Math.Round(net * 1.2m, 2, MidpointRounding.AwayFromZero);

    /// <summary>Requested amount, clamped to [0, paid].</summary>
    public static decimal ExpectedRefund(decimal requested, decimal paid) =>
        requested < 0m ? 0m : requested > paid ? paid : requested;
}
