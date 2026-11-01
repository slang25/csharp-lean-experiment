// Sidecar spec for NodaTime (written for LeanVerify, not part of NodaTime). Compiled into the same
// compilation, so it may use internal members. Each [InvariantFor] predicate is *assumed* for every
// parameter and `self` of that type, and *proven* at every construction site in translated code.
// The ranges are NodaTime's own constants and constructor checks (Offset.cs, Duration.cs, Instant.cs, LocalTime.cs).
using System;
using NodaTime;

namespace LeanVerify.Spec
{
    [AttributeUsage(AttributeTargets.Method)]
    internal sealed class InvariantForAttribute : Attribute
    {
        public InvariantForAttribute(Type type) => Type = type;
        public Type Type { get; }
    }

    internal static class NodaTimeInvariants
    {
        /// <summary>An offset is within ±18 hours (Offset.MinSeconds..MaxSeconds).</summary>
        [InvariantFor(typeof(Offset))]
        internal static bool OffsetIsInRange(Offset offset) =>
            Offset.MinSeconds <= offset.Seconds && offset.Seconds <= Offset.MaxSeconds;

        /// <summary>A duration's whole days are within ±2^24, and its nanosecond-of-day is within one day.</summary>
        [InvariantFor(typeof(Duration))]
        internal static bool DurationIsInRange(Duration duration) =>
            Duration.MinDays <= duration.FloorDays && duration.FloorDays <= Duration.MaxDays
            && 0 <= duration.NanosecondOfFloorDay && duration.NanosecondOfFloorDay < NodaConstants.NanosecondsPerDay;

        /// <summary>An instant is a valid duration since the epoch (its sentinels sit at the Duration extremes).</summary>
        [InvariantFor(typeof(Instant))]
        internal static bool InstantIsInRange(Instant instant) => DurationIsInRange(instant.TimeSinceEpoch);

        /// <summary>A local time is a nanosecond within one day (LocalTime's public factories check this).</summary>
        [InvariantFor(typeof(LocalTime))]
        internal static bool LocalTimeIsInRange(LocalTime time) =>
            0 <= time.NanosecondOfDay && time.NanosecondOfDay < NodaConstants.NanosecondsPerDay;
    }
}
