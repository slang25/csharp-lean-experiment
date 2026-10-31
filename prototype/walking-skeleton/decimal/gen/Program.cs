// PROTOTYPE: differential-test case generator for the Lean decimal model.
// Each line: op a(4 ints) b(4 ints) extra -> result(4 ints) | EXC <ExceptionName> | INT <n>
// Ints are decimal.GetBits: lo mid hi flags (scale in bits 16-23, sign in bit 31).
using System.Globalization;

var n = args.Length > 0 ? int.Parse(args[0]) : 20000;
var seed = args.Length > 1 ? int.Parse(args[1]) : 42;
var rng = new Random(seed);
var ops = args.Length > 2 ? args[2].Split(',') : ["add", "sub", "mul", "div", "rem", "cmp", "round", "trunc", "floor", "ceil", "neg", "abs", "max", "min", "toi32", "fromi32", "fromi64", "toi64"];

decimal[] edges =
[
    0m, 1m, -1m, 0.5m, -0.5m, 1.5m, 2.5m, -2.5m, 0.1m, 0.01m, 0.0m, 0.00m, 1.00m, 10m, 100m, 3m, 7m,
    decimal.MaxValue, decimal.MinValue, decimal.MaxValue - 1, 0.0000000000000000000000000001m,
    0.5000000000000000000000000001m, 79228162514264337593543950334m, 7.9228162514264337593543950335m,
    1.0000000000000000000000000000m, 0.3333333333333333333333333333m, 2147483647m, -2147483648m, 2147483647.5m,
    -2147483648.5m, 9223372036854775807m, 9223372036854775808m, 0.995m, 1.005m, -0.005m, 12345.6789m,
];

decimal RandomDecimal()
{
    if (rng.Next(6) == 0) return edges[rng.Next(edges.Length)];
    // Bias towards small mantissas and "finance-like" scales, but cover the whole space.
    var bits = rng.Next(5) switch { 0 => rng.Next(0, 97), 1 => rng.Next(0, 20), 2 => rng.Next(20, 64), 3 => rng.Next(64, 97), _ => rng.Next(0, 40) };
    var mant = RandomBig(bits);
    var lo = (int)(uint)(mant & 0xFFFFFFFF);
    var mid = (int)(uint)((mant >> 32) & 0xFFFFFFFF);
    var hi = (int)(uint)((mant >> 64) & 0xFFFFFFFF);
    var scale = (byte)(rng.Next(3) == 0 ? rng.Next(0, 29) : rng.Next(0, 9));
    return new decimal(lo, mid, hi, rng.Next(2) == 0, scale);
}

System.Numerics.BigInteger RandomBig(int bits)
{
    if (bits == 0) return 0;
    var bytes = new byte[(bits + 7) / 8 + 1];
    rng.NextBytes(bytes);
    bytes[^1] = 0;
    var v = new System.Numerics.BigInteger(bytes);
    return v & ((System.Numerics.BigInteger.One << bits) - 1);
}

string B(decimal d) => string.Join(" ", decimal.GetBits(d));
string Res(Func<string> f)
{
    try { return f(); }
    catch (Exception e) { return "EXC " + e.GetType().Name; }
}

var modes = Enum.GetValues<MidpointRounding>();
using var w = new StreamWriter(Console.OpenStandardOutput());
for (var i = 0; i < n; i++)
{
    var op = ops[rng.Next(ops.Length)];
    var a = RandomDecimal();
    var b = RandomDecimal();
    // Make small, nearby operands common so that rounding/cancellation paths are exercised too.
    if (rng.Next(8) == 0) b = a;
    var extra = 0;
    string r;
    switch (op)
    {
        case "add": r = Res(() => B(a + b)); break;
        case "sub": r = Res(() => B(a - b)); break;
        case "mul": r = Res(() => B(a * b)); break;
        case "div": r = Res(() => B(a / b)); break;
        case "rem": r = Res(() => B(a % b)); break;
        case "cmp": r = "INT " + a.CompareTo(b); break;
        case "round":
            var dec = rng.Next(0, 29);
            var mode = modes[rng.Next(modes.Length)];
            extra = dec * 10 + (int)mode;
            r = Res(() => B(Math.Round(a, dec, mode)));
            break;
        case "trunc": r = B(decimal.Truncate(a)); break;
        case "floor": r = B(decimal.Floor(a)); break;
        case "ceil": r = B(decimal.Ceiling(a)); break;
        case "neg": r = B(-a); break;
        case "abs": r = B(Math.Abs(a)); break;
        case "max": if (rng.Next(3) == 0) b = a * 1.0m == a ? a * 1.0m : b; r = B(Math.Max(a, b)); break;
        case "min": if (rng.Next(3) == 0) b = a * 1.0m == a ? a * 1.0m : b; r = B(Math.Min(a, b)); break;
        case "toi32": r = Res(() => "INT " + (int)a); break;
        case "toi64": r = Res(() => "INT " + (long)a); break;
        case "fromi32": { var x = rng.Next(4) == 0 ? (rng.Next(2) == 0 ? int.MinValue : int.MaxValue) : rng.Next(int.MinValue, int.MaxValue); extra = x; r = B(x); break; }
        case "fromi64": { var x = rng.NextInt64(long.MinValue, long.MaxValue); r = B(x); w.WriteLine($"{op} 0 0 0 0 0 0 0 0 {x.ToString(CultureInfo.InvariantCulture)} -> {r}"); continue; }
        default: throw new InvalidOperationException(op);
    }
    w.WriteLine($"{op} {B(a)} {B(b)} {extra} -> {r}");
}
