static int SafeDiv(int a, int b) => b == 0 ? 0 : a / b;
static int SignNoZero(int x) => x switch { < 0 => -1, > 0 => 1 };
static int MidNaive(int lo, int hi) => (lo + hi) / 2;
static void T(string n, Func<int> f) { try { Console.WriteLine($"{n} = {f()}"); } catch (Exception e) { Console.WriteLine($"{n} throws {e.GetType().Name}"); } }
T("SafeDiv(MinValue,-1)", () => SafeDiv(int.MinValue, -1));
T("SafeDiv(7,0)", () => SafeDiv(7, 0));
T("SignNoZero(0)", () => SignNoZero(0));
T("MidNaive(2e9,2.1e9)", () => MidNaive(2000000000, 2100000000));
