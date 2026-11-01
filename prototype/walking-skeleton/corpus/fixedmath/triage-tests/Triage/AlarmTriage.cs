using System;
using Xunit;

namespace FixMath.NET
{
    // One test per LeanVerify alarm: what the real code does at the input the alarm is about.
    // These assert today's behaviour, so "pass" means "the alarm's input behaves as described".
    public class AlarmTriage
    {
        static readonly Fix64 Tiny = Fix64.FromRaw(1);
        static readonly Fix64 MinusTiny = Fix64.FromRaw(-1);

        [Fact] public void Modulus_ByZero_Throws() => Assert.Throws<DivideByZeroException>(() => Fix64.One % Fix64.Zero);
        [Fact] public void Modulus_MinByMinusTiny_ReturnsZero() => Assert.Equal(Fix64.Zero, Fix64.MinValue % MinusTiny);
        [Fact] public void Division_ByZero_Throws() => Assert.Throws<DivideByZeroException>(() => Fix64.One / Fix64.Zero);
        [Fact] public void FastMod_ByZero_Throws() => Assert.Throws<DivideByZeroException>(() => Fix64.FastMod(Fix64.One, Fix64.Zero));
        [Fact] public void FastMod_MinByMinusTiny_ThrowsAsItsSummarySays()
        {
            // The <summary> says "throws if x == MinValue and y == -1"
            Assert.Throws<OverflowException>(() => Fix64.FastMod(Fix64.MinValue, MinusTiny));
        }

        [Fact] public void FromDecimal_TooLarge_Throws() => Assert.Throws<OverflowException>(() => (Fix64)2147483648m);
        [Fact] public void FromDecimal_MaxValue_Throws() => Assert.Throws<OverflowException>(() => (Fix64)decimal.MaxValue);
        [Fact] public void FromDecimal_MinValue_Throws() => Assert.Throws<OverflowException>(() => (Fix64)decimal.MinValue);
        [Fact] public void FromDecimal_MostNegativeRepresentable_Works() => Assert.Equal(Fix64.MinValue, (Fix64)(-2147483648m));

        [Fact] public void ToDecimal_Extremes_NeverThrow()
        {
            Assert.Equal(-2147483648m, (decimal)Fix64.MinValue);
            Assert.Equal(2147483647.99999999976716935634613037109375m, (decimal)Fix64.MaxValue);
            Assert.Equal(0.00000000023283064365386962890625m, (decimal)Tiny);
            Assert.Equal(-0.00000000023283064365386962890625m, (decimal)MinusTiny);
        }

        // Strict-mode alarms: do the wraps it flags reach the caller?
        [Fact] public void FastAbs_MinValue_IsMinValue_DocumentedUndefined() => Assert.Equal(Fix64.MinValue, Fix64.FastAbs(Fix64.MinValue));
        [Fact] public void Abs_MinValue_Saturates() => Assert.Equal(Fix64.MaxValue, Fix64.Abs(Fix64.MinValue));
        [Fact] public void Floor_Negative_KeepsSign() => Assert.Equal((Fix64)(-2), Fix64.Floor(Fix64.FromRaw(-0x180000000)));
        [Fact] public void Add_Saturates()
        {
            Assert.Equal(Fix64.MaxValue, Fix64.MaxValue + Fix64.One);
            Assert.Equal(Fix64.MinValue, Fix64.MinValue + Fix64.MinValue);
            Assert.Equal(Fix64.MinValue, Fix64.MinValue - Fix64.One);
            Assert.Equal(Fix64.MaxValue, Fix64.Zero - Fix64.MinValue);
        }
        [Fact] public void Ceiling_MaxValue_Saturates() => Assert.Equal(Fix64.MaxValue, Fix64.Ceiling(Fix64.MaxValue));
        [Fact] public void Round_MaxValue_Saturates() => Assert.Equal(Fix64.MaxValue, Fix64.Round(Fix64.MaxValue));
        [Fact] public void FastAdd_Wraps_AsDocumented() => Assert.Equal(Fix64.MinValue, Fix64.FastAdd(Fix64.MaxValue, Tiny));
        [Fact] public void FastSub_Wraps_AsDocumented() => Assert.Equal(Fix64.MaxValue, Fix64.FastSub(Fix64.MinValue, Tiny));
        // Not an alarm: the same out-of-range question for the conversion the tool can't model.
        [Fact] public void FromDouble_OutOfRange_Saturates_OnNet10() => Assert.Equal(Fix64.MaxValue, (Fix64)1e30);
        [Fact] public void FromLong_Wraps_PinnedByTheProjectsOwnTest()
        {
            // Fix64Tests.LongToFix64AndBack pins exactly this.
            Assert.Equal(int.MinValue, (long)(Fix64)(int.MaxValue + 1L));
            Assert.Equal(Fix64.Zero, (Fix64)(1L << 32));
        }
    }
}
