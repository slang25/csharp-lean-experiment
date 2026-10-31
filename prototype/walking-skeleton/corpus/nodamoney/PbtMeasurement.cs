using NodaMoney;
using CsCheck;
var eur = CurrencyInfo.FromCode("EUR");
bool Prop(FastMoney m) => m.Amount == 0m || ((-m).Amount == -m.Amount && -(-m) == m);
for (var run = 0; run < 3; run++)
{
    try { Gen.Long.Sample(t => Prop(FastMoney.FromOACurrency(t, eur)), iter: 10_000); Console.WriteLine("pass"); }
    catch (Exception e) { Console.WriteLine(string.Join(" | ", e.Message.Split('\n').Take(4)).Replace("\r","")); }
}
// What does CsCheck's long generator actually produce near the extremes?
var hits = 0; var rnd = new Random(1);
foreach (var t in Gen.Long.Array[10_000].Single()) if (t == long.MinValue) hits++;
Console.WriteLine($"long.MinValue drawn {hits} times in 10,000 samples of Gen.Long");
