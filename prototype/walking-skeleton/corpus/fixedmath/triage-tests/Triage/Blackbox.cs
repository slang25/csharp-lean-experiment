using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using Xunit;
using Xunit.Abstractions;

namespace FixMath.NET
{
    // Not a LeanVerify result: a calibration of what the tool cannot reach. It asks the hunt's own question
    // ("does it throw something undocumented?") of the out-of-subset methods, and checks + - * / % against an exact
    // BigInteger oracle, over edge-biased raw values.
    public class Blackbox
    {
        readonly ITestOutputHelper _o;
        public Blackbox(ITestOutputHelper o) { _o = o; }

        static long[] Values()
        {
            var v = new HashSet<long> { long.MinValue, long.MinValue + 1, long.MaxValue, long.MaxValue - 1, 0, 1, -1, 2, -2,
                0x3243F6A88, 0x1921FB544, 0x6487ED511, -0x3243F6A88, -0x1921FB544, -0x6487ED511, 7244019458077122842, -7244019458077122842 };
            for (var s = 0; s < 64; s++)
                foreach (var d in new long[] { -1, 0, 1 })
                {
                    var p = unchecked((1L << s) + d);
                    v.Add(p); v.Add(unchecked(-p));
                }
            var r = new Random(20261101);
            for (var i = 0; i < 400; i++) { v.Add(r.NextInt64(long.MinValue, long.MaxValue)); v.Add(r.NextInt64(-1L << 36, 1L << 36)); }
            return v.ToArray();
        }

        static readonly BigInteger One = BigInteger.One << 32;
        static long Sat(BigInteger x) => x > long.MaxValue ? long.MaxValue : x < long.MinValue ? long.MinValue : (long)x;

        static BigInteger FloorShift(BigInteger n)
        {
            var q = BigInteger.DivRem(n, One, out var rem);
            return rem.Sign < 0 ? q - 1 : q;
        }

        [Fact]
        public void Oracle_AddSubMulDivMod_Report()
        {
            var vals = Values();
            var bad = new Dictionary<string, (int n, string first)>();
            void Note(string k, string ex) { bad[k] = bad.TryGetValue(k, out var c) ? (c.n + 1, c.first) : (1, ex); }
            long pairs = 0, satAdd = 0, fastMulDiffers = 0;
            foreach (var a in vals)
            foreach (var b in vals)
            {
                pairs++;
                if (Sat((BigInteger)a + b) != unchecked(a + b)) satAdd++;
                if (Sat(FloorShift((BigInteger)a * b)) != Fix64.FastMul(Fix64.FromRaw(a), Fix64.FromRaw(b)).RawValue) fastMulDiffers++;
                var (x, y) = (Fix64.FromRaw(a), Fix64.FromRaw(b));
                var (ba, bb) = ((BigInteger)a, (BigInteger)b);
                if ((x + y).RawValue != Sat(ba + bb)) Note("+", $"{a} + {b}");
                if ((x - y).RawValue != Sat(ba - bb)) Note("-", $"{a} - {b}");
                // Multiplication: within 1 ulp of the exact product, saturated.
                var mul = (x * y).RawValue;
                var exactMul = ba * bb;
                var flo = FloorShift(exactMul);
                if (mul != Sat(flo) && mul != Sat(flo + 1)) Note("*", $"{a} * {b} got {mul} want~{Sat(flo)}");
                if (b != 0)
                {
                    var div = (x / y).RawValue;
                    var exact = (ba << 33) / bb; // truncated, one extra bit
                    var round = (exact + exact.Sign) / 2;
                    if (BigInteger.Abs(div - Sat(round)) > 1) Note("/", $"{a} / {b} got {div} want~{Sat(round)}");
                    if (!(a == long.MinValue && b == -1) && (x % y).RawValue != a % b) Note("%", $"{a} % {b}");
                }
            }
            _o.WriteLine($"pairs checked: {pairs}; add saturated in {satAdd}; FastMul differs from the oracle in {fastMulDiffers} (control: oracle can see overflow)");
            foreach (var kv in bad) _o.WriteLine($"MISMATCH {kv.Key}: {kv.Value.n} cases, first {kv.Value.first}");
            if (bad.Count == 0) _o.WriteLine("no mismatches");
        }

        [Fact]
        public void Trig_AroundLutEdges_ThrowReport()
        {
            // Every raw value within ±40000 of each multiple of pi/2 up to ±64 quarter turns: LUT index edges.
            long calls = 0;
            var seen = new Dictionary<string, (int n, string first)>();
            void Note(string k, string ex) { seen[k] = seen.TryGetValue(k, out var c) ? (c.n + 1, c.first) : (1, ex); }
            for (var k = -64; k <= 64; k++)
                for (var d = -40000L; d <= 40000; d++)
                {
                    var raw = k * 0x1921FB544L + d;
                    calls++;
                    var x = Fix64.FromRaw(raw);
                    try { Fix64.Sin(x); } catch (Exception e) { Note($"Sin {e.GetType().Name}", raw.ToString()); }
                    try { Fix64.Cos(x); } catch (Exception e) { Note($"Cos {e.GetType().Name}", raw.ToString()); }
                    try { Fix64.Tan(x); } catch (Exception e) { Note($"Tan {e.GetType().Name}", raw.ToString()); }
                    try { Fix64.FastSin(x); } catch (Exception e) { Note($"FastSin {e.GetType().Name}", raw.ToString()); }
                }
            _o.WriteLine($"trig inputs: {calls}");
            foreach (var kv in seen) _o.WriteLine($"THROW {kv.Key}: {kv.Value.n} cases, first {kv.Value.first}");
            if (seen.Count == 0) _o.WriteLine("no exceptions");
        }

        [Fact]
        public void Unreachable_Methods_ThrowReport()
        {
            var vals = Values();
            var unary = new (string, Func<Fix64, Fix64>, Type[])[]
            {
                ("Sqrt", Fix64.Sqrt, new[] { typeof(ArgumentOutOfRangeException) }),
                ("Ln", Fix64.Ln, new[] { typeof(ArgumentOutOfRangeException) }),
                ("Sin", Fix64.Sin, Type.EmptyTypes), ("FastSin", Fix64.FastSin, Type.EmptyTypes),
                ("Cos", Fix64.Cos, Type.EmptyTypes), ("FastCos", Fix64.FastCos, Type.EmptyTypes),
                ("Tan", Fix64.Tan, Type.EmptyTypes), ("Atan", Fix64.Atan, Type.EmptyTypes),
                ("Acos", Fix64.Acos, new[] { typeof(ArgumentOutOfRangeException) }),
            };
            var seen = new Dictionary<string, (int n, string first)>();
            void Note(string k, string ex) { seen[k] = seen.TryGetValue(k, out var c) ? (c.n + 1, c.first) : (1, ex); }
            foreach (var (name, f, documented) in unary)
                foreach (var a in vals)
                    try { f(Fix64.FromRaw(a)); }
                    catch (Exception e) { if (!documented.Contains(e.GetType())) Note($"{name} {e.GetType().Name}", a.ToString()); }
            foreach (var a in vals)
            foreach (var b in vals)
            {
                try { Fix64.Atan2(Fix64.FromRaw(a), Fix64.FromRaw(b)); }
                catch (Exception e) { Note($"Atan2 {e.GetType().Name}", $"{a},{b}"); }
                try { Fix64.Pow(Fix64.FromRaw(a), Fix64.FromRaw(b)); }
                catch (Exception e)
                {
                    var documentedCase = e is DivideByZeroException && a == 0 && b < 0 || e is ArgumentOutOfRangeException && a < 0 && b != 0;
                    if (!documentedCase) Note($"Pow {e.GetType().Name}", $"{a},{b}");
                }
            }
            foreach (var kv in seen) _o.WriteLine($"THROW {kv.Key}: {kv.Value.n} cases, first {kv.Value.first}");
            if (seen.Count == 0) _o.WriteLine("no undocumented exceptions");
        }
    }
}
