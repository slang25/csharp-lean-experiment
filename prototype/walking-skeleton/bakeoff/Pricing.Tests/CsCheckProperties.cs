using CsCheck;

namespace Shop.Tests;

/// <summary>CsCheck generators for the Requires domains.</summary>
internal static class CsGens
{
    /// <summary>An amount in whole pennies, in [minPounds, maxPounds + 0.99].</summary>
    public static Gen<decimal> Pennies(int minPounds, int maxPounds) =>
        Gen.Select(Gen.Int[minPounds, maxPounds], Gen.Int[0, 99], (p, c) => p + c / 100m);

    /// <summary>A non-negative amount to the tenth of a penny (three decimal places).</summary>
    public static Gen<decimal> Thousandths(int maxPounds) =>
        Gen.Select(Gen.Int[0, maxPounds], Gen.Int[0, 999], (p, m) => p + m / 1000m);

    /// <summary>A bid/ask pair with 0 &lt;= bid &lt;= ask, anywhere in the int range.</summary>
    public static readonly Gen<(int Bid, int Ask)> BidAsk =
        Gen.Select(Gen.Int[0, int.MaxValue], Gen.Int[0, int.MaxValue], (a, b) => (Math.Min(a, b), Math.Max(a, b)));
}

public class LineTotalPenceCsCheck
{
    static readonly Gen<(int, int)> Domain = Gen.Select(Gen.Int[0, 100_000], Gen.Int[0, 10_000_000]);

    [Fact]
    public void Is_non_negative() =>
        Domain.Sample((q, p) => Spec.LineTotalIsNonNegative(q, p, Pricing.LineTotalPence(q, p)));

    [Fact]
    public void Is_quantity_times_unit_price() =>
        Domain.Sample((q, p) => (long)Pricing.LineTotalPence(q, p) == Spec.ExpectedLineTotal(q, p));
}

public class MidPricePenceCsCheck
{
    [Fact]
    public void Is_between_bid_and_ask() =>
        CsGens.BidAsk.Sample(p => Spec.MidIsBetween(p.Bid, p.Ask, Pricing.MidPricePence(p.Bid, p.Ask)));

    [Fact]
    public void Is_the_mean_rounded_down() =>
        CsGens.BidAsk.Sample(p => Pricing.MidPricePence(p.Bid, p.Ask) == Spec.ExpectedMid(p.Bid, p.Ask));
}

public class SpreadPenceCsCheck
{
    [Fact]
    public void Is_non_negative() =>
        CsGens.BidAsk.Sample(p => Spec.SpreadIsNonNegative(p.Bid, p.Ask, Pricing.SpreadPence(p.Bid, p.Ask)));

    [Fact]
    public void Bid_plus_spread_is_ask() =>
        CsGens.BidAsk.Sample(p => (long)p.Bid + Pricing.SpreadPence(p.Bid, p.Ask) == p.Ask);
}

public class SafeRatioCsCheck
{
    [Fact]
    public void Never_throws() =>
        Gen.Select(Gen.Int, Gen.Int).Sample((n, d) => { Pricing.SafeRatio(n, d); });

    [Fact]
    public void Zero_denominator_gives_zero() =>
        Gen.Int.Sample(n => Pricing.SafeRatio(n, 0) == 0);

    [Fact]
    public void Otherwise_is_integer_division() =>
        Gen.Select(Gen.Int, Gen.Int)
           .Where((n, d) => d != 0 && !(n == int.MinValue && d == -1))
           .Sample((n, d) => Pricing.SafeRatio(n, d) == n / d);
}

public class ToPenniesCommercialCsCheck
{
    [Fact]
    public void Satisfies_Ensures() =>
        CsGens.Thousandths(1_000_000_000 - 1).Sample(a => Spec.IsNearestPennyHalvesUp(a, Pricing.ToPenniesCommercial(a)));

    [Fact]
    public void Satisfies_Ensures_for_arbitrary_precision_amounts() =>
        Gen.Decimal[0m, 1_000_000_000m].Sample(a => Spec.IsNearestPennyHalvesUp(a, Pricing.ToPenniesCommercial(a)));

    [Fact]
    public void Rounds_halves_away_from_zero() =>
        CsGens.Thousandths(1_000_000_000 - 1).Sample(a => Pricing.ToPenniesCommercial(a) == Spec.ExpectedCommercial(a));

    [Fact]
    public void Whole_pennies_are_unchanged() =>
        CsGens.Pennies(0, 1_000_000_000 - 1).Sample(a => Pricing.ToPenniesCommercial(a) == a);
}

public class DeliveryChargeCsCheck
{
    static readonly Gen<decimal> Domain = CsGens.Pennies(0, 1_000);

    [Fact]
    public void Satisfies_Ensures() =>
        Domain.Sample(t => Spec.FreeFrom150(t, Pricing.DeliveryCharge(t)));

    [Fact]
    public void Matches_the_free_from_150_rule() =>
        Domain.Sample(t => Pricing.DeliveryCharge(t) == Spec.ExpectedDelivery(t));

    [Fact]
    public void Never_increases_as_the_order_grows() =>
        Gen.Select(Domain, Domain).Sample((a, b) =>
        {
            var (lo, hi) = a <= b ? (a, b) : (b, a);
            return Pricing.DeliveryCharge(hi) <= Pricing.DeliveryCharge(lo);
        });
}

public class SplitThreeWaysCsCheck
{
    static readonly Gen<decimal> Domain = CsGens.Pennies(0, 1_000_000_000 - 1);

    [Fact]
    public void Shares_add_up() =>
        Domain.Sample(t => Spec.SharesAddUp(t, Pricing.SplitThreeWays(t)));

    [Fact]
    public void Shares_are_whole_pennies() =>
        Domain.Sample(t => Spec.SharesArePennies(t, Pricing.SplitThreeWays(t)));

    [Fact]
    public void Leftover_pennies_go_on_the_third_share() =>
        Domain.Sample(t => Spec.LeftoverOnThird(Pricing.SplitThreeWays(t)));
}

public class AddVatCsCheck
{
    static readonly Gen<decimal> Domain = CsGens.Pennies(0, 1_000_000_000 - 1);

    [Fact]
    public void Satisfies_Ensures() =>
        Domain.Sample(n => Spec.GrossIsSane(n, Pricing.AddVat(n)));

    [Fact]
    public void Is_net_plus_20_percent_rounded_half_up() =>
        Domain.Sample(n => Pricing.AddVat(n) == Spec.ExpectedGross(n));

    [Fact]
    public void Is_within_half_a_penny_of_exact_vat() =>
        Domain.Sample(n => Math.Abs(Pricing.AddVat(n) - n * 1.2m) <= 0.005m);
}

public class RefundCsCheck
{
    static readonly Gen<(decimal, decimal)> Domain =
        Gen.Select(CsGens.Pennies(-1_000_000, 1_000_000), CsGens.Pennies(0, 1_000_000));

    [Fact]
    public void Satisfies_Ensures() =>
        Domain.Sample((r, p) => Spec.RefundIsCapped(r, p, Pricing.Refund(r, p)));

    [Fact]
    public void Satisfies_Ensures_for_arbitrary_decimals() =>
        Gen.Select(Gen.Decimal, Gen.Decimal[0m, decimal.MaxValue])
           .Sample((r, p) => Spec.RefundIsCapped(r, p, Pricing.Refund(r, p)));

    [Fact]
    public void Is_requested_clamped_to_paid() =>
        Domain.Sample((r, p) => Pricing.Refund(r, p) == Spec.ExpectedRefund(r, p));
}

public class AverageOrderValueCsCheck
{
    [Fact]
    public void Never_throws_and_is_within_half_a_penny() =>
        Gen.Select(CsGens.Pennies(0, 1_000_000_000 - 1), Gen.Int[0, 1_000]).Sample((spend, orders) =>
        {
            decimal result = Pricing.AverageOrderValue(spend, orders);
            return orders == 0 ? result == 0m : Math.Abs(result - spend / orders) <= 0.005m;
        });

    [Fact]
    public void Is_whole_pennies() =>
        Gen.Select(CsGens.Pennies(0, 1_000_000_000 - 1), Gen.Int[1, 10_000])
           .Sample((spend, orders) => Spec.IsWholePennies(Pricing.AverageOrderValue(spend, orders)));
}

public class UnitPriceCsCheck
{
    static readonly Gen<(decimal, int)> Domain = Gen.Select(CsGens.Pennies(0, 999_999), Gen.Int[1, 1000]);

    [Fact]
    public void Reconciles_with_the_line_total() =>
        Domain.Sample((total, q) => Spec.Reconciles(total, q, Pricing.UnitPrice(total, q)));

    [Fact]
    public void Is_non_negative_and_at_most_the_line_total() =>
        Domain.Sample((total, q) =>
        {
            decimal unit = Pricing.UnitPrice(total, q);
            return unit >= 0m && unit <= total;
        });
}
