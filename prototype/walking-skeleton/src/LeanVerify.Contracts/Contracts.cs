// PROTOTYPE (walking skeleton) — throwaway contract surface, not the real API.
using System;
using System.Diagnostics;

namespace LeanVerify;

/// <summary>Marks a method as a verified method: translated to Lean and its contracts proven.</summary>
[AttributeUsage(AttributeTargets.Method)]
public sealed class LeanVerifyAttribute : Attribute { }

/// <summary>Postcondition: names a static bool predicate taking the method's parameters plus the result.</summary>
[AttributeUsage(AttributeTargets.Method, AllowMultiple = true)]
public sealed class EnsuresAttribute(string predicate) : Attribute
{
    public string Predicate { get; } = predicate;
}

public static class Contract
{
    /// <summary>Precondition. Erased at runtime; becomes a hypothesis of every proof obligation.</summary>
    [Conditional("LEANVERIFY_RUNTIME_CHECKS")]
    public static void Requires(bool condition) { }

    /// <summary>Termination measure for a recursive method: must decrease (and stay ≥ 0) on every recursive call.</summary>
    [Conditional("LEANVERIFY_RUNTIME_CHECKS")]
    public static void Decreases(int measure) { }
}
