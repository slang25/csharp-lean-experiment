namespace NodaMoney.Tests.FastMoneyUnaryOperatorsSpec;

public class NegateFastMoney
{
    private static readonly Currency Eur = CurrencyInfo.FromCode("EUR");

    // FastMoney's documented range is -922,337,203,685,477.5808 to 922,337,203,685,477.5807
    // (OLE Automation Currency: a long scaled by 10,000), so the lowest value has no positive counterpart.

    [Fact]
    public void NegateOperator_OneEur_ReturnMinusOneEur()
    {
        // Arrange
        var money = new FastMoney(1m, Eur);

        // Act
        var result = -money;

        // Assert
        result.Should().Be(new FastMoney(-1m, Eur));
    }

    [Fact]
    public void NegateOperator_LowestDocumentedValue_ThrowOverflowExceptionWithFastMoneyMessage()
    {
        // Arrange
        var lowest = new FastMoney(-922_337_203_685_477.5808m, Eur);

        // Act
        Action action = () => _ = -lowest;

        // Assert: like Add/Subtract at the edges, overflow should throw, not wrap
        action.Should().Throw<OverflowException>()
            .WithMessage("Value was either too large or too small for a FastMoney.");
    }

    [Fact]
    public void NegateOperator_LowestDocumentedValue_ResultMustNotBeNegative()
    {
        // Arrange
        var lowest = new FastMoney(-922_337_203_685_477.5808m, Eur);

        // Act
        FastMoney? result = null;
        try { result = -lowest; } catch (OverflowException) { /* acceptable */ }

        // Assert: whatever happens, negating a negative amount must never return a negative amount
        result?.Amount.Should().BeGreaterThanOrEqualTo(0m);
    }
}
