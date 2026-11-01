using System;

namespace LeanVerify.Spec
{
    [AttributeUsage(AttributeTargets.Method)]
    public sealed class InvariantForAttribute(Type type) : Attribute { public Type Type { get; } = type; }

    public static class RegressionInvariants
    {
        [InvariantFor(typeof(Regressions.Pos))]
        public static bool PosIsNonNegative(Regressions.Pos p) => p.X >= 0;
    }
}
