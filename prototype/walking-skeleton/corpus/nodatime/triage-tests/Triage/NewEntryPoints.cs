using System;
using System.Linq;
using System.Numerics;
using NodaTime;
using NodaTime.HighPerformance;
using NodaTime.Text;
using Xunit;

namespace LvTriage
{
    // Calibration, not a LeanVerify result. The hunt reports no obligations at all for the 55 operators and
    // constructors it newly reaches. So run them at the extremes, against an independent oracle where one exists.
    public class NewEntryPoints
    {
        static void Order<T>(T[] sorted, Func<T, T, bool> lt, Func<T, T, bool> le, Func<T, T, bool> gt, Func<T, T, bool> ge, Func<T, T, bool> eq, Func<T, T, bool> ne)
        {
            for (int a = 0; a < sorted.Length; a++)
                for (int b = 0; b < sorted.Length; b++)
                {
                    var (x, y) = (sorted[a], sorted[b]);
                    Assert.Equal(a < b, lt(x, y)); Assert.Equal(a <= b, le(x, y));
                    Assert.Equal(a > b, gt(x, y)); Assert.Equal(a >= b, ge(x, y));
                    Assert.Equal(a == b, eq(x, y)); Assert.Equal(a != b, ne(x, y));
                }
        }

        [Fact] public void Duration_Comparisons() => Order(
            new[] { Duration.MinValue, Duration.FromNanoseconds(long.MinValue), -Duration.Epsilon, Duration.Zero, Duration.Epsilon, Duration.FromDays(1) - Duration.Epsilon, Duration.FromDays(1), Duration.FromNanoseconds(long.MaxValue), Duration.MaxValue },
            (a, b) => a < b, (a, b) => a <= b, (a, b) => a > b, (a, b) => a >= b, (a, b) => a == b, (a, b) => a != b);

        [Fact] public void Instant_Comparisons_IncludingSentinels() => Order(
            new[] { Instant.BeforeMinValue, Instant.MinValue, Instant.FromUnixTimeTicks(-1), Instant.FromUnixTimeTicks(0), Instant.FromUnixTimeTicks(1), Instant.MaxValue, Instant.AfterMaxValue },
            (a, b) => a < b, (a, b) => a <= b, (a, b) => a > b, (a, b) => a >= b, (a, b) => a == b, (a, b) => a != b);

        [Fact] public void LocalTime_Comparisons() => Order(
            new[] { LocalTime.MinValue, LocalTime.FromNanosecondsSinceMidnight(1), LocalTime.Noon, LocalTime.MaxValue },
            (a, b) => a < b, (a, b) => a <= b, (a, b) => a > b, (a, b) => a >= b, (a, b) => a == b, (a, b) => a != b);

        [Fact] public void Duration64_Comparisons() => Order(
            new[] { Duration64.MinValue, Duration64.FromNanoseconds(-1), Duration64.Zero, Duration64.FromNanoseconds(1), Duration64.MaxValue },
            (a, b) => a < b, (a, b) => a <= b, (a, b) => a > b, (a, b) => a >= b, (a, b) => a == b, (a, b) => a != b);

        [Fact] public void Instant64_Comparisons() => Order(
            new[] { Instant64.MinValue, Instant64.FromUnixTimeSeconds(-1), Instant64.FromUnixTimeSeconds(0), Instant64.FromUnixTimeSeconds(1), Instant64.MaxValue },
            (a, b) => a < b, (a, b) => a <= b, (a, b) => a > b, (a, b) => a >= b, (a, b) => a == b, (a, b) => a != b);

        [Fact] public void UnaryPlus_IsIdentity()
        {
            Assert.Equal(Duration.MinValue, +Duration.MinValue);
            Assert.Equal(Duration.MaxValue, +Duration.MaxValue);
            Assert.Equal(Offset.MinValue, +Offset.MinValue);
            Assert.Equal(Duration64.MinValue, +Duration64.MinValue);
            var p = Period.FromWeeks(int.MaxValue);
            Assert.Same(p, +p);
        }

        // Value-type equality that a wrong field comparison would break.
        [Fact] public void Equalities_SeeEveryComponent()
        {
            var iso = new LocalDate(2024, 2, 29);
            var julian = new LocalDate(2024, 2, 29, CalendarSystem.Julian);
            Assert.False(iso == julian); Assert.True(iso != julian);
            Assert.True(iso == new LocalDate(2024, 2, 29));
            Assert.False(iso == new LocalDate(2024, 3, 1));

            var ldt = iso + LocalTime.Noon;
            Assert.Equal(new LocalDateTime(2024, 2, 29, 12, 0), ldt);
            Assert.True(ldt == iso.At(LocalTime.Noon)); Assert.False(ldt != iso.At(LocalTime.Noon));
            Assert.False(ldt == iso + LocalTime.Midnight);
            Assert.False(ldt == julian + LocalTime.Noon);

            Assert.True(new AnnualDate(2, 29) == new AnnualDate(2, 29));
            Assert.True(new AnnualDate(2, 29) != new AnnualDate(3, 1));

            Assert.True(new YearMonth(2024, 2) == new YearMonth(2024, 2));
            Assert.True(new YearMonth(2024, 2) != new YearMonth(2024, 3));
            Assert.True(new YearMonth(2024, 2) != new YearMonth(2024, 2, CalendarSystem.Julian));

            Assert.True(Offset.MaxValue == Offset.FromHours(18));
            Assert.True(Offset.MaxValue != Offset.MinValue);

            var od = new OffsetDate(iso, Offset.FromHours(1));
            Assert.Equal(iso, od.Date); Assert.Equal(Offset.FromHours(1), od.Offset);
            Assert.True(od == new OffsetDate(iso, Offset.FromHours(1)));
            Assert.True(od != new OffsetDate(iso, Offset.FromHours(2)));
            Assert.True(od != new OffsetDate(julian, Offset.FromHours(1)));
        }

        [Fact] public void Interval_Constructor_AndEquality()
        {
            var a = new Interval(Instant.MinValue, Instant.MaxValue);
            Assert.Equal(Instant.MinValue, a.Start); Assert.Equal(Instant.MaxValue, a.End);
            Assert.True(a == new Interval(Instant.MinValue, Instant.MaxValue));
            Assert.True(a != new Interval(Instant.MinValue, Instant.MinValue));
            Assert.Throws<ArgumentOutOfRangeException>(() => new Interval(Instant.MaxValue, Instant.MinValue));
            // Interval's explicit throw is documented; the same-instant case isn't an error.
            Assert.Equal(Duration.Zero, new Interval(Instant.MaxValue, Instant.MaxValue).Duration);
        }

        [Fact] public void Offset_Constructors_KeepTheirParts()
        {
            var dt = new LocalDateTime(2024, 2, 29, 12, 0);
            foreach (var off in new[] { Offset.MinValue, Offset.Zero, Offset.MaxValue })
            {
                var odt = new OffsetDateTime(dt, off);
                Assert.Equal(dt, odt.LocalDateTime); Assert.Equal(off, odt.Offset);
                var ot = new OffsetTime(LocalTime.MaxValue, off);
                Assert.Equal(LocalTime.MaxValue, ot.TimeOfDay); Assert.Equal(off, ot.Offset);
            }
        }

        [Fact] public void Trivial_Public_Constructors_DoNotThrow()
        {
            _ = new InvalidPatternException();
            _ = new NodaTime.TimeZones.BclDateTimeZoneSource();
        }
    }
}
