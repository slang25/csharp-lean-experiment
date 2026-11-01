namespace Shop.Tests;

public class LineTotalPenceTests
{
    [Theory]
    [InlineData(0, 0, 0)]
    [InlineData(0, 10_000_000, 0)]
    [InlineData(100_000, 0, 0)]
    [InlineData(1, 1, 1)]
    [InlineData(1, 499, 499)]
    [InlineData(3, 250, 750)]
    [InlineData(12, 1_999, 23_988)]
    [InlineData(100_000, 21_474, 2_147_400_000)] // largest-ish product that still fits in an int
    public void Typical_and_small_values(int quantity, int unit, int expected) =>
        Assert.Equal(expected, Pricing.LineTotalPence(quantity, unit));

    [Theory]
    [InlineData(100_000, 21_475)]      // 2,147,500,000 > int.MaxValue
    [InlineData(1_000, 10_000_000)]    // £100,000 x 1,000 units
    [InlineData(100_000, 10_000_000)]  // the documented caps: 100,000 units at £100,000 each
    public void Large_orders_within_the_caps_are_exact_and_non_negative(int quantity, int unit)
    {
        long expected = (long)quantity * unit;
        int result = Pricing.LineTotalPence(quantity, unit);
        Assert.True(Spec.LineTotalIsNonNegative(quantity, unit, result), $"result was {result}");
        Assert.Equal(expected, (long)result);
    }
}

public class MidPricePenceTests
{
    [Theory]
    [InlineData(0, 0, 0)]
    [InlineData(100, 100, 100)]
    [InlineData(100, 200, 150)]
    [InlineData(100, 101, 100)] // rounded down
    [InlineData(99, 102, 100)]  // 100.5 -> 100
    [InlineData(0, 1, 0)]
    [InlineData(0, int.MaxValue, int.MaxValue / 2)]
    public void Typical_values_round_down(int bid, int ask, int expected) =>
        Assert.Equal(expected, Pricing.MidPricePence(bid, ask));

    [Theory]
    [InlineData(int.MaxValue, int.MaxValue)]
    [InlineData(int.MaxValue - 1, int.MaxValue)]
    [InlineData(1_500_000_000, 1_500_000_002)]
    [InlineData(1, int.MaxValue)]
    public void Large_prices_do_not_overflow(int bid, int ask)
    {
        int result = Pricing.MidPricePence(bid, ask);
        Assert.True(Spec.MidIsBetween(bid, ask, result), $"mid({bid}, {ask}) = {result}");
        Assert.Equal(Spec.ExpectedMid(bid, ask), result);
    }
}

public class SpreadPenceTests
{
    [Theory]
    [InlineData(0, 0, 0)]
    [InlineData(5, 5, 0)]
    [InlineData(100, 150, 50)]
    [InlineData(0, int.MaxValue, int.MaxValue)]
    [InlineData(int.MaxValue, int.MaxValue, 0)]
    [InlineData(1, int.MaxValue, int.MaxValue - 1)]
    public void Spread_is_ask_minus_bid(int bid, int ask, int expected)
    {
        int result = Pricing.SpreadPence(bid, ask);
        Assert.Equal(expected, result);
        Assert.True(Spec.SpreadIsNonNegative(bid, ask, result));
    }
}

public class SafeRatioTests
{
    [Theory]
    [InlineData(0, 0, 0)]
    [InlineData(10, 0, 0)]
    [InlineData(-10, 0, 0)]
    [InlineData(int.MaxValue, 0, 0)]
    [InlineData(int.MinValue, 0, 0)]
    [InlineData(10, 2, 5)]
    [InlineData(10, 3, 3)]
    [InlineData(-10, 3, -3)] // integer division truncates toward zero
    [InlineData(10, -3, -3)]
    [InlineData(0, 7, 0)]
    [InlineData(int.MaxValue, 1, int.MaxValue)]
    [InlineData(int.MinValue, 1, int.MinValue)]
    [InlineData(int.MaxValue, -1, -int.MaxValue)]
    public void Divides_and_zero_denominator_gives_zero(int n, int d, int expected) =>
        Assert.Equal(expected, Pricing.SafeRatio(n, d));

    [Fact]
    public void Never_throws_even_for_MinValue_over_minus_one()
    {
        var ex = Record.Exception(() => Pricing.SafeRatio(int.MinValue, -1));
        Assert.Null(ex);
    }
}

public class ToPenniesCommercialTests
{
    [Theory]
    [InlineData("2.345", "2.35")]   // the doc-comment example
    [InlineData("0.005", "0.01")]
    [InlineData("0.025", "0.03")]
    [InlineData("2.355", "2.36")]
    [InlineData("1.125", "1.13")]
    [InlineData("999999999.995", "1000000000.00")]
    public void Halves_round_away_from_zero(string amount, string expected) =>
        Assert.Equal(decimal.Parse(expected), Pricing.ToPenniesCommercial(decimal.Parse(amount)));

    [Theory]
    [InlineData("0", "0")]
    [InlineData("2.344", "2.34")]
    [InlineData("2.346", "2.35")]
    [InlineData("1.999", "2.00")]
    [InlineData("0.004", "0.00")]
    [InlineData("0.0049999", "0.00")]
    [InlineData("0.0050001", "0.01")]
    [InlineData("12.34", "12.34")]
    [InlineData("1000000000", "1000000000")]
    public void Non_halves_round_to_nearest_penny(string amount, string expected) =>
        Assert.Equal(decimal.Parse(expected), Pricing.ToPenniesCommercial(decimal.Parse(amount)));

    [Theory]
    [InlineData("2.345")]
    [InlineData("0.005")]
    [InlineData("7.777")]
    [InlineData("0")]
    public void Satisfies_its_Ensures(string amount)
    {
        decimal a = decimal.Parse(amount);
        Assert.True(Spec.IsNearestPennyHalvesUp(a, Pricing.ToPenniesCommercial(a)));
    }
}

public class DeliveryChargeTests
{
    [Theory]
    [InlineData("0", "4.99")]
    [InlineData("0.01", "4.99")]
    [InlineData("49.99", "4.99")]
    [InlineData("149.99", "4.99")]
    [InlineData("149.999", "4.99")]
    [InlineData("150.01", "0")]
    [InlineData("200", "0")]
    [InlineData("1000000", "0")]
    public void Charges_499_below_150_and_nothing_above(string total, string expected) =>
        Assert.Equal(decimal.Parse(expected), Pricing.DeliveryCharge(decimal.Parse(total)));

    [Theory]
    [InlineData("150")]
    [InlineData("150.00")]
    public void Exactly_150_is_free(string total)
    {
        decimal t = decimal.Parse(total);
        decimal charge = Pricing.DeliveryCharge(t);
        Assert.Equal(0m, charge);
        Assert.True(Spec.FreeFrom150(t, charge));
    }
}

public class SplitThreeWaysTests
{
    [Theory]
    [InlineData("0", "0", "0")]
    [InlineData("0.01", "0", "0.01")]
    [InlineData("0.03", "0.01", "0.01")]
    [InlineData("0.04", "0.01", "0.02")]
    [InlineData("1.00", "0.33", "0.34")]
    [InlineData("10", "3.33", "3.34")]
    [InlineData("30", "10", "10")]
    [InlineData("100", "33.33", "33.34")]
    [InlineData("1000000000", "333333333.33", "333333333.34")]
    public void Splits_with_leftover_on_third(string total, string share, string third)
    {
        decimal t = decimal.Parse(total);
        var s = Pricing.SplitThreeWays(t);
        Assert.Equal(new Split(decimal.Parse(share), decimal.Parse(share), decimal.Parse(third)), s);
    }

    [Theory]
    [InlineData("0.02")]
    [InlineData("0.05")]
    [InlineData("2.00")]
    [InlineData("20.00")]
    [InlineData("999999999.99")]
    public void Two_leftover_pennies_go_on_the_third_share(string total)
    {
        decimal t = decimal.Parse(total);
        var s = Pricing.SplitThreeWays(t);
        Assert.True(Spec.LeftoverOnThird(s), $"SplitThreeWays({t}) = {s}");
        Assert.Equal(Spec.ExpectedSplit(t), s);
    }

    [Theory]
    [InlineData("0")]
    [InlineData("0.01")]
    [InlineData("0.02")]
    [InlineData("12.34")]
    [InlineData("999999999.99")]
    [InlineData("1000000000")]
    public void Satisfies_its_Ensures(string total)
    {
        decimal t = decimal.Parse(total);
        var s = Pricing.SplitThreeWays(t);
        Assert.True(Spec.SharesAddUp(t, s));
        Assert.True(Spec.SharesArePennies(t, s));
        Assert.True(s.First >= 0 && s.Second >= 0 && s.Third >= 0);
    }
}

public class AddVatTests
{
    [Theory]
    [InlineData("0", "0")]
    [InlineData("0.01", "0.01")]    // 0.012
    [InlineData("0.03", "0.04")]    // 0.036
    [InlineData("0.04", "0.05")]    // 0.048
    [InlineData("1", "1.20")]
    [InlineData("10", "12")]
    [InlineData("9.99", "11.99")]   // 11.988
    [InlineData("99.99", "119.99")] // 119.988
    [InlineData("12.34", "14.81")]  // 14.808
    [InlineData("1000000000", "1200000000")]
    [InlineData("999999999.99", "1199999999.99")] // 1199999999.988
    public void Adds_twenty_percent_to_the_penny(string net, string gross) =>
        Assert.Equal(decimal.Parse(gross), Pricing.AddVat(decimal.Parse(net)));

    [Theory]
    [InlineData("0")]
    [InlineData("0.01")]
    [InlineData("0.02")]
    [InlineData("123.45")]
    [InlineData("1000000000")]
    public void Never_less_than_net_and_whole_pennies(string net)
    {
        decimal n = decimal.Parse(net);
        Assert.True(Spec.GrossIsSane(n, Pricing.AddVat(n)));
    }
}

public class RefundTests
{
    [Theory]
    [InlineData("50", "100", "50")]
    [InlineData("100", "100", "100")]
    [InlineData("150", "100", "100")]
    [InlineData("0", "100", "0")]
    [InlineData("-10", "100", "0")]
    [InlineData("-0.01", "0", "0")]
    [InlineData("10", "0", "0")]
    [InlineData("0", "0", "0")]
    [InlineData("0.01", "1000000", "0.01")]
    [InlineData("79228162514264337593543950335", "5", "5")]
    [InlineData("-79228162514264337593543950335", "5", "0")]
    public void Clamps_to_between_zero_and_paid(string requested, string paid, string expected)
    {
        decimal r = decimal.Parse(requested), p = decimal.Parse(paid);
        decimal result = Pricing.Refund(r, p);
        Assert.Equal(decimal.Parse(expected), result);
        Assert.True(Spec.RefundIsCapped(r, p, result));
    }
}

public class AverageOrderValueTests
{
    [Theory]
    [InlineData("0", 1, "0")]
    [InlineData("0", 5, "0")]
    [InlineData("100", 1, "100")]
    [InlineData("100", 4, "25")]
    [InlineData("10", 4, "2.50")]
    [InlineData("100", 3, "33.33")]
    [InlineData("200", 3, "66.67")]
    [InlineData("1000000000", 1, "1000000000")]
    [InlineData("1000000000", 3, "333333333.33")]
    [InlineData("1", int.MaxValue, "0")]
    public void Averages_to_the_penny(string spend, int orders, string expected) =>
        Assert.Equal(decimal.Parse(expected), Pricing.AverageOrderValue(decimal.Parse(spend), orders));

    // Requires(orders >= 0): a customer with no orders is a valid input. The dashboard should show 0
    // (the same convention SafeRatio uses), not crash.
    [Theory]
    [InlineData("0")]
    [InlineData("100")]
    public void No_orders_gives_zero_rather_than_throwing(string spend)
    {
        decimal result = 0m;
        var ex = Record.Exception(() => result = Pricing.AverageOrderValue(decimal.Parse(spend), 0));
        Assert.Null(ex);
        Assert.Equal(0m, result);
    }
}

public class UnitPriceTests
{
    [Theory]
    [InlineData("0", 1, "0")]
    [InlineData("0", 1000, "0")]
    [InlineData("10", 1, "10")]
    [InlineData("10", 4, "2.5")]
    [InlineData("1000000", 1000, "1000")]
    [InlineData("12.34", 2, "6.17")]
    public void Divides_evenly(string total, int quantity, string expected)
    {
        decimal t = decimal.Parse(total);
        decimal unit = Pricing.UnitPrice(t, quantity);
        Assert.Equal(decimal.Parse(expected), unit);
        Assert.True(Spec.Reconciles(t, quantity, unit));
    }

    [Theory]
    [InlineData("1", 3)]
    [InlineData("10", 3)]
    [InlineData("100", 7)]
    [InlineData("0.01", 1000)]
    [InlineData("1000000", 999)]
    public void Reconciles_when_not_evenly_divisible(string total, int quantity)
    {
        decimal t = decimal.Parse(total);
        decimal unit = Pricing.UnitPrice(t, quantity);
        Assert.True(Spec.Reconciles(t, quantity, unit), $"{unit} x {quantity} = {unit * quantity}, not {t}");
    }
}
