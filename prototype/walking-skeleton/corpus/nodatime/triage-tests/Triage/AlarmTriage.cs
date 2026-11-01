using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using NodaTime;
using NodaTime.HighPerformance;
using Xunit;

namespace LvTriage
{
    // One group per LeanVerify alarm: what the real code does at the input the alarm is about.
    // These assert today's behaviour, so "pass" means "the alarm's input behaves as described".
    public class CheckedBuild
    {
        // Every result below depends on this; a harness compiled without it would prove nothing.
        [Fact]
        public void HarnessIsCompiledWithCheckedArithmetic()
        {
            int max = int.MaxValue, one = 1;
            Assert.Throws<OverflowException>(() => max + one);
        }
    }

    // LV0010: Duration.cs 1234 and 1236. <exception cref="OverflowException"> documented.
    public class DurationToInt64Nanoseconds
    {
        static readonly Duration Eps = Duration.Epsilon;

        // The four unproven sites: each has an input that reaches it.
        [Fact] public void Negative_Multiply_Overflows() => Assert.Throws<OverflowException>(() => Duration.MinValue.ToInt64Nanoseconds());
        [Fact] public void Negative_Subtract_Overflows() => Assert.Throws<OverflowException>(() => (Duration.FromNanoseconds(long.MinValue) - Eps).ToInt64Nanoseconds());
        [Fact] public void Positive_Multiply_Overflows() => Assert.Throws<OverflowException>(() => Duration.MaxValue.ToInt64Nanoseconds());
        [Fact] public void Positive_Add_Overflows() => Assert.Throws<OverflowException>(() => (Duration.FromNanoseconds(long.MaxValue) + Eps).ToInt64Nanoseconds());

        // The exception is honest: the true value is out of range, and values in range don't throw.
        [Fact] public void ExactLimits_RoundTrip()
        {
            Assert.Equal(long.MaxValue, Duration.FromNanoseconds(long.MaxValue).ToInt64Nanoseconds());
            Assert.Equal(long.MinValue, Duration.FromNanoseconds(long.MinValue).ToInt64Nanoseconds());
        }

        // Strict alarm: Duration.cs 1251, unchecked(days * NanosecondsPerDay + nanoOfDay). The guard
        // IsInt64Representable limits days, so the wrap must not reach a caller. Oracle: exact BigInteger.
        [Fact] public void GuardedUncheckedPath_NeverWraps_AroundEveryBoundaryDay()
        {
            const long perDay = NodaConstants.NanosecondsPerDay;
            BigInteger lo = long.MinValue, hi = long.MaxValue;
            int representable = 0, tooLow = 0, tooHigh = 0;
            // Every day around both limits, where Int64 representability ends, and a coarse sweep between them.
            var boundaryDays = Enumerable.Range(-106760, 21).Concat(Enumerable.Range(106740, 21));
            var coarseDays = Enumerable.Range(-100, 201).Select(i => i * 1000);
            foreach (int days in boundaryDays.Concat(coarseDays))
                foreach (long nano in new[] { 0L, 1L, perDay / 2, perDay - 1 })
                {
                    var d = new Duration(days, nano);
                    BigInteger exact = (BigInteger) days * perDay + nano;
                    if (exact >= lo && exact <= hi) { Assert.Equal((long) exact, d.ToInt64Nanoseconds()); representable++; }
                    else
                    {
                        Assert.Throws<OverflowException>(() => d.ToInt64Nanoseconds());
                        if (exact < lo) tooLow++; else tooHigh++;
                    }
                }
            // Both limits must really have been crossed, not just one of them.
            Assert.True(representable > 100 && tooLow > 10 && tooHigh > 10, $"{representable} {tooLow} {tooHigh}");
        }
    }

    // LV0010: HighPerformance/Instant64.cs 299 and 300. <exception cref="OverflowException"> documented.
    public class Instant64FromInstant
    {
        static readonly Duration Eps = Duration.Epsilon;

        [Fact] public void Positive_Multiply_Overflows() => Assert.Throws<OverflowException>(() => Instant64.FromInstant(Instant.MaxValue));
        [Fact] public void Positive_Add_Overflows() => Assert.Throws<OverflowException>(() => Instant64.FromInstant(Instant64.MaxValue.ToInstant() + Eps));
        [Fact] public void Negative_Multiply_Overflows() => Assert.Throws<OverflowException>(() => Instant64.FromInstant(Instant.MinValue));
        [Fact] public void Negative_Subtract_Overflows() => Assert.Throws<OverflowException>(() => Instant64.FromInstant(Instant64.MinValue.ToInstant() - Eps));
        [Fact] public void Sentinels_Overflow()
        {
            Assert.Throws<OverflowException>(() => Instant64.FromInstant(Instant.BeforeMinValue));
            Assert.Throws<OverflowException>(() => Instant64.FromInstant(Instant.AfterMaxValue));
        }
        [Fact] public void ExactLimits_RoundTrip()
        {
            Assert.Equal(Instant64.MinValue, Instant64.FromInstant(Instant64.MinValue.ToInstant()));
            Assert.Equal(Instant64.MaxValue, Instant64.FromInstant(Instant64.MaxValue.ToInstant()));
        }
    }

    // LV0010: Period.cs 864-871, the TotalNanoseconds sum reached from Normalize. All 14 are heartbeat
    // timeouts in Lean, so a witness per site is what shows each one is real.
    public class PeriodNormalize
    {
        static readonly Period Big = Period.FromNanoseconds(long.MaxValue);

        public static TheoryData<string, Period> MultiplySites => new()
        {
            { "ticks", Period.FromTicks(long.MaxValue) },
            { "milliseconds", Period.FromMilliseconds(long.MaxValue) },
            { "seconds", Period.FromSeconds(long.MaxValue) },
            { "minutes", Period.FromMinutes(long.MaxValue) },
            { "hours", Period.FromHours(long.MaxValue) },
            { "days", Period.FromDays(int.MaxValue) },
            { "weeks", Period.FromWeeks(int.MaxValue) },
        };
        [Theory, MemberData(nameof(MultiplySites))]
        public void EachMultiply_Overflows(string site, Period p) { _ = site; Assert.Throws<OverflowException>(() => p.Normalize()); }

        public static TheoryData<string, Period> AddSites => new()
        {
            { "+ticks", Big + Period.FromTicks(1) },
            { "+milliseconds", Big + Period.FromMilliseconds(1) },
            { "+seconds", Big + Period.FromSeconds(1) },
            { "+minutes", Big + Period.FromMinutes(1) },
            { "+hours", Big + Period.FromHours(1) },
            { "+days", Big + Period.FromDays(1) },
            { "+weeks", Big + Period.FromWeeks(1) },
        };
        [Theory, MemberData(nameof(AddSites))]
        public void EachAdd_Overflows(string site, Period p) { _ = site; Assert.Throws<OverflowException>(() => p.Normalize()); }

        // Period.cs 908, (int)(total / NanosecondsPerDay), carries the same tool label but cannot throw:
        // |long| / 86.4e12 is at most 106751 days. The Lean timeout says nothing about it; these are the extremes.
        [Fact] public void DaysCast_CannotOverflow_AtBothExtremes()
        {
            Assert.Equal(106751, Period.FromNanoseconds(long.MaxValue).Normalize().Days);
            Assert.Equal(-106751, Period.FromNanoseconds(long.MinValue).Normalize().Days);
        }

        // The documentation warns of this: the sum is representable (MaxValue + 100 - 1e9) but an intermediate isn't.
        [Fact] public void DocumentedSpuriousOverflow_WhenPositiveAndNegativeBalance() =>
            Assert.Throws<OverflowException>(() => (Big + Period.FromTicks(1) + Period.FromSeconds(-1)).Normalize());
    }

    // Strict alarm: Period.cs 436, unchecked(end.NanosecondOfDay - start.NanosecondOfDay).
    public class PeriodNanosecondsBetween
    {
        [Fact] public void LocalTime_PublicRange_IsWithinOneDay()
        {
            Assert.Equal(0L, LocalTime.MinValue.NanosecondOfDay);
            Assert.Equal(NodaConstants.NanosecondsPerDay - 1, LocalTime.MaxValue.NanosecondOfDay);
            Assert.Equal(0L, default(LocalTime).NanosecondOfDay);
            Assert.Throws<ArgumentOutOfRangeException>(() => LocalTime.FromNanosecondsSinceMidnight(NodaConstants.NanosecondsPerDay));
            Assert.Throws<ArgumentOutOfRangeException>(() => LocalTime.FromNanosecondsSinceMidnight(-1));
        }
        [Fact] public void Extremes_DoNotWrap()
        {
            Assert.Equal(NodaConstants.NanosecondsPerDay - 1, Period.NanosecondsBetween(LocalTime.MinValue, LocalTime.MaxValue));
            Assert.Equal(1 - NodaConstants.NanosecondsPerDay, Period.NanosecondsBetween(LocalTime.MaxValue, LocalTime.MinValue));
        }
    }

    // The sidecar invariants are assumptions. These are the extreme values the public API exposes, including
    // Instant's sentinels, and the ways it could leave the range.
    public class InvariantsHoldAtTheEdges
    {
        static bool D(Duration d) => LeanVerify.Spec.NodaTimeInvariants.DurationIsInRange(d);
        [Fact] public void Durations() { Assert.True(D(Duration.MinValue)); Assert.True(D(Duration.MaxValue)); Assert.True(D(default)); }
        [Fact] public void DurationArithmetic_CannotLeaveTheRange()
        {
            Assert.Throws<ArgumentOutOfRangeException>(() => Duration.MaxValue + Duration.Epsilon);
            Assert.Throws<ArgumentOutOfRangeException>(() => Duration.MinValue - Duration.Epsilon);
        }
        [Fact] public void Instants()
        {
            foreach (var i in new[] { Instant.MinValue, Instant.MaxValue, Instant.BeforeMinValue, Instant.AfterMaxValue, default })
                Assert.True(LeanVerify.Spec.NodaTimeInvariants.InstantIsInRange(i), i.ToString());
        }
        [Fact] public void Offsets()
        {
            foreach (var o in new[] { Offset.MinValue, Offset.MaxValue, default })
                Assert.True(LeanVerify.Spec.NodaTimeInvariants.OffsetIsInRange(o));
            Assert.Throws<ArgumentOutOfRangeException>(() => Offset.MaxValue + Offset.FromSeconds(1));
        }
    }

    // The LocalTime invariant added for the NanosecondsBetween alarm. LocalTime's constructor is [Trusted] with only a
    // Debug check, so this is the evidence for the assumption: public factories reject, and arithmetic wraps within a day.
    public class LocalTimeInvariant
    {
        static bool Ok(LocalTime t) => LeanVerify.Spec.NodaTimeInvariants.LocalTimeIsInRange(t);

        [Fact] public void Extremes() { Assert.True(Ok(LocalTime.MinValue)); Assert.True(Ok(LocalTime.MaxValue)); Assert.True(Ok(default)); }
        [Fact] public void Factories_RejectOutOfRange()
        {
            Assert.Throws<ArgumentOutOfRangeException>(() => LocalTime.FromTicksSinceMidnight(NodaConstants.TicksPerDay));
            Assert.Throws<ArgumentOutOfRangeException>(() => LocalTime.FromTicksSinceMidnight(-1));
            Assert.Throws<ArgumentOutOfRangeException>(() => LocalTime.FromSecondsSinceMidnight(86400));
            Assert.Throws<ArgumentOutOfRangeException>(() => LocalTime.FromHoursSinceMidnight(24));
        }
        [Fact] public void Arithmetic_StaysInRange_AtEdgesAndOnSeededRandomDeltas()
        {
            var rng = new Random(20261101);
            var starts = new[] { LocalTime.MinValue, LocalTime.MaxValue, LocalTime.Noon };
            var deltas = new List<long> { 1, -1, long.MaxValue, long.MinValue, NodaConstants.NanosecondsPerDay, -NodaConstants.NanosecondsPerDay };
            for (int i = 0; i < 10000; i++) deltas.Add(rng.NextInt64(long.MinValue, long.MaxValue));
            foreach (var t in starts)
                foreach (var d in deltas)
                {
                    Assert.True(Ok(t.PlusNanoseconds(d)));
                    Assert.True(Ok(t.PlusTicks(d)));
                    Assert.True(Ok(t.PlusMilliseconds(d)));
                    Assert.True(Ok(t.PlusSeconds(d)));
                    Assert.True(Ok(t.PlusMinutes(d)));
                    Assert.True(Ok(t.PlusHours(d)));
                }
        }
    }

    // What the hunt proved in both modes; a cheap cross-check that "proven" matches the running code.
    public class ProvenSitesAtTheExtremes
    {
        [Fact] public void UnixTime_NeverThrows_EvenOnSentinels()
        {
            foreach (var i in new[] { Instant.MinValue, Instant.MaxValue, Instant.BeforeMinValue, Instant.AfterMaxValue })
            {
                _ = i.ToUnixTimeSeconds();
                _ = i.ToUnixTimeMilliseconds();
            }
        }
    }
}
