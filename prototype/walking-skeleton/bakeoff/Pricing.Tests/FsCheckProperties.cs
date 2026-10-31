using FsCheck;
using FsCheck.Fluent;
using FsCheck.Xunit;

namespace Shop.Tests;

/// <summary>Generators for the Requires domains, with simple shrinkers so failures report a minimal case.</summary>
internal static class FsGens
{
    public static Arbitrary<int> IntRange(int lo, int hi) =>
        Arb.From(Gen.Choose(lo, hi), x => ShrinkTowards(Math.Clamp(0, lo, hi), x));

    /// <summary>The usual integer shrink: the target, then values ever closer to x (x - d/2, x - d/4, ...).</summary>
    static IEnumerable<int> ShrinkTowards(int target, int x)
    {
        for (long d = (long)x - target; d != 0; d /= 2)
            yield return (int)(x - d);
    }

    /// <summary>An amount in whole pennies, in [minPounds, maxPounds + 0.99].</summary>
    public static Arbitrary<decimal> Pennies(int minPounds, int maxPounds) =>
        Arb.Zip(IntRange(minPounds, maxPounds), IntRange(0, 99))
           .Convert(t => t.Item1 + t.Item2 / 100m, d => ((int)decimal.Truncate(d), (int)((d - decimal.Truncate(d)) * 100m)));

    /// <summary>A non-negative amount to the tenth of a penny (three decimal places).</summary>
    public static Arbitrary<decimal> Thousandths(int maxPounds) =>
        Arb.Zip(IntRange(0, maxPounds), IntRange(0, 999))
           .Convert(t => t.Item1 + t.Item2 / 1000m, d => ((int)decimal.Truncate(d), (int)((d - decimal.Truncate(d)) * 1000m)));

    /// <summary>A bid/ask pair with 0 &lt;= bid &lt;= ask, anywhere in the int range.</summary>
    public static Arbitrary<(int Bid, int Ask)> BidAsk() =>
        Arb.Zip(IntRange(0, int.MaxValue), IntRange(0, int.MaxValue))
           .Convert(t => (Math.Min(t.Item1, t.Item2), Math.Max(t.Item1, t.Item2)), p => (p.Item1, p.Item2));
}

public class LineTotalPenceFsCheck
{
    static Arbitrary<(int, int)> Domain => Arb.Zip(FsGens.IntRange(0, 100_000), FsGens.IntRange(0, 10_000_000));

    [Property(MaxTest = 10000)]
    public Property Is_non_negative() =>
        Prop.ForAll(Domain, t => Spec.LineTotalIsNonNegative(t.Item1, t.Item2, Pricing.LineTotalPence(t.Item1, t.Item2)));

    [Property(MaxTest = 10000)]
    public Property Is_quantity_times_unit_price() =>
        Prop.ForAll(Domain, t => (long)Pricing.LineTotalPence(t.Item1, t.Item2) == Spec.ExpectedLineTotal(t.Item1, t.Item2));
}

public class MidPricePenceFsCheck
{
    [Property(MaxTest = 10000)]
    public Property Is_between_bid_and_ask() =>
        Prop.ForAll(FsGens.BidAsk(), p => Spec.MidIsBetween(p.Bid, p.Ask, Pricing.MidPricePence(p.Bid, p.Ask)));

    [Property(MaxTest = 10000)]
    public Property Is_the_mean_rounded_down() =>
        Prop.ForAll(FsGens.BidAsk(), p => Pricing.MidPricePence(p.Bid, p.Ask) == Spec.ExpectedMid(p.Bid, p.Ask));
}

public class SpreadPenceFsCheck
{
    [Property(MaxTest = 10000)]
    public Property Is_non_negative() =>
        Prop.ForAll(FsGens.BidAsk(), p => Spec.SpreadIsNonNegative(p.Bid, p.Ask, Pricing.SpreadPence(p.Bid, p.Ask)));

    [Property(MaxTest = 10000)]
    public Property Bid_plus_spread_is_ask() =>
        Prop.ForAll(FsGens.BidAsk(), p => (long)p.Bid + Pricing.SpreadPence(p.Bid, p.Ask) == p.Ask);
}

public class SafeRatioFsCheck
{
    [Property(MaxTest = 10000)]
    public bool Never_throws(int numerator, int denominator)
    {
        Pricing.SafeRatio(numerator, denominator);
        return true;
    }

    [Property(MaxTest = 10000)]
    public Property Never_throws_across_the_full_int_range() =>
        Prop.ForAll(Arb.Zip(FsGens.IntRange(int.MinValue, int.MaxValue), FsGens.IntRange(int.MinValue, int.MaxValue)),
            t => { Pricing.SafeRatio(t.Item1, t.Item2); return true; });

    [Property(MaxTest = 10000)]
    public bool Zero_denominator_gives_zero(int numerator) => Pricing.SafeRatio(numerator, 0) == 0;

    [Property(MaxTest = 10000)]
    public Property Otherwise_is_integer_division() =>
        Prop.ForAll(Arb.Zip(FsGens.IntRange(int.MinValue, int.MaxValue), FsGens.IntRange(int.MinValue, int.MaxValue)),
            t => t.Item2 == 0 || (t.Item1 == int.MinValue && t.Item2 == -1)
                || Pricing.SafeRatio(t.Item1, t.Item2) == t.Item1 / t.Item2);
}

public class ToPenniesCommercialFsCheck
{
    [Property(MaxTest = 10000)]
    public Property Satisfies_Ensures() =>
        Prop.ForAll(FsGens.Thousandths(1_000_000_000 - 1), a => Spec.IsNearestPennyHalvesUp(a, Pricing.ToPenniesCommercial(a)));

    [Property(MaxTest = 10000)]
    public Property Rounds_halves_away_from_zero() =>
        Prop.ForAll(FsGens.Thousandths(1_000_000_000 - 1), a => Pricing.ToPenniesCommercial(a) == Spec.ExpectedCommercial(a));

    [Property(MaxTest = 10000)]
    public Property Whole_pennies_are_unchanged() =>
        Prop.ForAll(FsGens.Pennies(0, 1_000_000_000 - 1), a => Pricing.ToPenniesCommercial(a) == a);
}

public class DeliveryChargeFsCheck
{
    [Property(MaxTest = 10000)]
    public Property Satisfies_Ensures() =>
        Prop.ForAll(FsGens.Pennies(0, 1_000), t => Spec.FreeFrom150(t, Pricing.DeliveryCharge(t)));

    [Property(MaxTest = 10000)]
    public Property Matches_the_free_from_150_rule() =>
        Prop.ForAll(FsGens.Pennies(0, 1_000), t => Pricing.DeliveryCharge(t) == Spec.ExpectedDelivery(t));

    [Property(MaxTest = 10000)]
    public Property Never_increases_as_the_order_grows() =>
        Prop.ForAll(Arb.Zip(FsGens.Pennies(0, 1_000), FsGens.Pennies(0, 1_000)), t =>
        {
            var (lo, hi) = t.Item1 <= t.Item2 ? (t.Item1, t.Item2) : (t.Item2, t.Item1);
            return Pricing.DeliveryCharge(hi) <= Pricing.DeliveryCharge(lo);
        });
}

public class SplitThreeWaysFsCheck
{
    static Arbitrary<decimal> Domain => FsGens.Pennies(0, 1_000_000_000 - 1);

    [Property(MaxTest = 10000)]
    public Property Shares_add_up() =>
        Prop.ForAll(Domain, t => Spec.SharesAddUp(t, Pricing.SplitThreeWays(t)));

    [Property(MaxTest = 10000)]
    public Property Shares_are_whole_pennies() =>
        Prop.ForAll(Domain, t => Spec.SharesArePennies(t, Pricing.SplitThreeWays(t)));

    [Property(MaxTest = 10000)]
    public Property Leftover_pennies_go_on_the_third_share() =>
        Prop.ForAll(Domain, t => Spec.LeftoverOnThird(Pricing.SplitThreeWays(t)));
}

public class AddVatFsCheck
{
    static Arbitrary<decimal> Domain => FsGens.Pennies(0, 1_000_000_000 - 1);

    [Property(MaxTest = 10000)]
    public Property Satisfies_Ensures() =>
        Prop.ForAll(Domain, n => Spec.GrossIsSane(n, Pricing.AddVat(n)));

    [Property(MaxTest = 10000)]
    public Property Is_net_plus_20_percent_rounded_half_up() =>
        Prop.ForAll(Domain, n => Pricing.AddVat(n) == Spec.ExpectedGross(n));

    [Property(MaxTest = 10000)]
    public Property Is_within_half_a_penny_of_exact_vat() =>
        Prop.ForAll(Domain, n => Math.Abs(Pricing.AddVat(n) - n * 1.2m) <= 0.005m);
}

public class RefundFsCheck
{
    static Arbitrary<(decimal, decimal)> Domain => Arb.Zip(FsGens.Pennies(-1_000_000, 1_000_000), FsGens.Pennies(0, 1_000_000));

    [Property(MaxTest = 10000)]
    public Property Satisfies_Ensures() =>
        Prop.ForAll(Domain, t => Spec.RefundIsCapped(t.Item1, t.Item2, Pricing.Refund(t.Item1, t.Item2)));

    [Property(MaxTest = 10000)]
    public Property Is_requested_clamped_to_paid() =>
        Prop.ForAll(Domain, t => Pricing.Refund(t.Item1, t.Item2) == Spec.ExpectedRefund(t.Item1, t.Item2));
}

public class AverageOrderValueFsCheck
{
    [Property(MaxTest = 10000)]
    public Property Never_throws_and_is_within_half_a_penny() =>
        Prop.ForAll(Arb.Zip(FsGens.Pennies(0, 1_000_000_000 - 1), ArbMap.Default.ArbFor<NonNegativeInt>()), t =>
        {
            var (spend, orders) = (t.Item1, t.Item2.Get);
            decimal result = Pricing.AverageOrderValue(spend, orders);
            return orders == 0 ? result == 0m : Math.Abs(result - spend / orders) <= 0.005m;
        });

    [Property(MaxTest = 10000)]
    public Property Is_whole_pennies() =>
        Prop.ForAll(Arb.Zip(FsGens.Pennies(0, 1_000_000_000 - 1), FsGens.IntRange(1, 10_000)),
            t => Spec.IsWholePennies(Pricing.AverageOrderValue(t.Item1, t.Item2)));
}

public class UnitPriceFsCheck
{
    static Arbitrary<(decimal, int)> Domain => Arb.Zip(FsGens.Pennies(0, 999_999), FsGens.IntRange(1, 1000));

    [Property(MaxTest = 10000)]
    public Property Reconciles_with_the_line_total() =>
        Prop.ForAll(Domain, t => Spec.Reconciles(t.Item1, t.Item2, Pricing.UnitPrice(t.Item1, t.Item2)));

    [Property(MaxTest = 10000)]
    public Property Is_non_negative_and_at_most_the_line_total() =>
        Prop.ForAll(Domain, t =>
        {
            decimal unit = Pricing.UnitPrice(t.Item1, t.Item2);
            return unit >= 0m && unit <= t.Item1;
        });
}
