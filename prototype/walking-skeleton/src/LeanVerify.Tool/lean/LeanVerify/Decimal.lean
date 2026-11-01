/-!
# A faithful model of .NET `System.Decimal` (PROTOTYPE)

A decimal is `(-1)^neg * mant / 10^scale` with `mant < 2^96` and `scale ≤ 28`. The *representation*
matters (`1.0m` and `1.00m` differ in scale and print differently), but C# `==`/`CompareTo` compare
*values*. So `Dec` has structural equality, and C# equality is `Dec.eqv`, defined via `units`: the
value as an integer number of 10^-28 steps. Every operation below is checked bit-for-bit against .NET
by differential testing (see `DiffTest.lean`).
-/
namespace LeanVerify

structure Dec where
  neg : Bool
  mant : Nat
  scale : Nat
  deriving Repr, DecidableEq, Inhabited

/-- How a decimal operation can fail (mirrors the .NET exception). -/
inductive DecError where
  | overflow | divideByZero
  deriving Repr, DecidableEq

namespace Dec

def mantLimit : Nat := 2 ^ 96
def maxScale : Nat := 28

/-- The value in units of 10^-28. Exact: every decimal is an integer number of these units. -/
def units (d : Dec) : Int :=
  let m : Int := (d.mant * 10 ^ (28 - d.scale) : Nat)
  if d.neg then -m else m

/-- C# `==` on decimals: value equality (`1.0m == 1.00m`, `-0m == 0m`). -/
def eqv (a b : Dec) : Bool := a.units == b.units

def ofInt (i : Int) : Dec := ⟨i < 0, i.natAbs, 0⟩
def ofInt32 (i : Int32) : Dec := ofInt i.toInt
def ofInt64 (i : Int64) : Dec := ofInt i.toInt

/-- Literal `m * 10^-scale` (the compiler keeps the literal's scale: `1.50m` has scale 2). -/
def lit (neg : Bool) (mant scale : Nat) : Dec := ⟨neg, mant, scale⟩

def zero : Dec := ⟨false, 0, 0⟩

/-- Midpoint rounding modes, numbered as in `System.MidpointRounding`. -/
inductive Rounding where
  | toEven | awayFromZero | toZero | toNegativeInfinity | toPositiveInfinity
  deriving Repr, DecidableEq

def Rounding.ofCode : Nat → Rounding
  | 0 => .toEven | 1 => .awayFromZero | 2 => .toZero | 3 => .toNegativeInfinity | _ => .toPositiveInfinity

/-- Divide magnitude `n` by `10^k` and round according to `mode`; `neg` is the sign of the value. -/
def divPow10Round (mode : Rounding) (neg : Bool) (n k : Nat) : Nat :=
  let p := 10 ^ k
  let q := n / p
  let r := n % p
  if r = 0 then q else
  match mode with
  | .toZero => q
  | .awayFromZero => if 2 * r ≥ p then q + 1 else q
  | .toEven => if 2 * r > p ∨ (2 * r = p ∧ q % 2 = 1) then q + 1 else q
  | .toNegativeInfinity => if neg then q + 1 else q
  | .toPositiveInfinity => if neg then q else q + 1

/-- Rounding for directed integer functions (`Truncate`, `Floor`, `Ceiling`). -/
def roundTo (mode : Rounding) (d : Dec) (decimals : Nat) : Dec :=
  if d.scale ≤ decimals then d
  else ⟨d.neg, divPow10Round mode d.neg d.mant (d.scale - decimals), decimals⟩

def truncate (d : Dec) : Dec := roundTo .toZero d 0
def floor (d : Dec) : Dec := roundTo .toNegativeInfinity d 0
def ceiling (d : Dec) : Dec := roundTo .toPositiveInfinity d 0
def negate (d : Dec) : Dec := { d with neg := !d.neg }
def abs (d : Dec) : Dec := { d with neg := false }

/-- `Math.Round(d, decimals, mode)`. `decimals` outside 0..28 throws ArgumentOutOfRange in .NET;
    the translator only emits literal decimals in range. -/
def round (d : Dec) (decimals : Nat) (mode : Rounding) : Dec := roundTo mode d decimals

/-- Fit an exact signed value `n * 10^-s` into a decimal: drop digits (round half to even) until the
    mantissa fits in 96 bits and the scale is ≤ 28. Overflow if that needs a negative scale. -/
def fit (neg : Bool) (n s : Nat) : Except DecError Dec :=
  go n s 0 (s + 30)
where
  -- k digits dropped so far; fuel bounds the search.
  go (n s k fuel : Nat) : Except DecError Dec :=
    match fuel with
    | 0 => .error .overflow
    | fuel + 1 =>
      if k ≤ s then
        let m := divPow10Round .toEven neg n k
        if s - k ≤ 28 ∧ m < mantLimit then .ok ⟨neg, m, s - k⟩ else go n s (k + 1) fuel
      else .error .overflow

/-- Signed magnitude at a common scale. -/
def aligned (d : Dec) (s : Nat) : Int :=
  let m : Int := (d.mant * 10 ^ (s - d.scale) : Nat)
  if d.neg then -m else m

/-- Round `n / d` half to even (`d > 0`). -/
def rhe (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then q + 1 else q

/-- `a + b` (spec: research/decimal-semantics.md, from DecCalc.cs). The result scale is the larger
    operand scale, reduced by `fit` only if the mantissa overflows. A zero result takes the sign of the
    smaller-scale operand (the first if equal); if that operand is zero, the other is returned as is. -/
def add (a b : Dec) : Except DecError Dec :=
  if a.scale = b.scale then
    let t := aligned a a.scale + aligned b a.scale
    fit (if t = 0 then a.neg else decide (t < 0)) t.natAbs a.scale
  else
    let (L, R) := if a.scale < b.scale then (a, b) else (b, a)
    if L.mant = 0 then .ok R
    else
      let t := aligned L R.scale + aligned R R.scale
      fit (if t = 0 then L.neg else decide (t < 0)) t.natAbs R.scale

def sub (a b : Dec) : Except DecError Dec := add a (negate b)

def mul (a b : Dec) : Except DecError Dec :=
  let neg := a.neg != b.neg
  let sp := a.scale + b.scale
  let p := a.mant * b.mant
  if a.mant < 2 ^ 32 ∧ b.mant < 2 ^ 32 then
    if sp ≤ 28 then .ok ⟨neg, p, sp⟩
    else if sp > 47 then .ok ⟨false, 0, 0⟩
    else .ok ⟨neg, rhe p (10 ^ (sp - 28)), 28⟩
  else if p = 0 then .ok ⟨false, 0, 0⟩
  else if p < 2 ^ 96 ∧ sp ≤ 28 then .ok ⟨neg, p, sp⟩
  else fit neg p sp

/-- Largest scale `s ≤ sMax` at which `num / den`, rounded half to even, fits in 96 bits. -/
def fitND (num den sMax : Nat) : Except DecError (Nat × Nat) :=
  go sMax (sMax + 1)
where
  go (s fuel : Nat) : Except DecError (Nat × Nat) :=
    match fuel with
    | 0 => .error .overflow
    | fuel + 1 =>
      let m := rhe (num * 10 ^ s) den
      if m < mantLimit then .ok (m, s)
      else if s = 0 then .error .overflow else go (s - 1) fuel

def stripZeros (m s : Nat) (fuel : Nat := 29) : Nat × Nat :=
  match fuel with
  | 0 => (m, s)
  | fuel + 1 => if s > 0 ∧ m % 10 = 0 then stripZeros (m / 10) (s - 1) fuel else (m, s)

/-- `a / b`: exact at the natural scale `sa - sb` keeps that scale; otherwise as many digits as fit
    (scale ≤ 28), rounded half to even, then all trailing zeros are stripped. -/
def div (a b : Dec) : Except DecError Dec :=
  if b.mant = 0 then .error .divideByZero else
  let neg := a.neg != b.neg
  if a.mant % b.mant = 0 then
    let q := a.mant / b.mant
    if a.scale ≥ b.scale then .ok ⟨neg, q, a.scale - b.scale⟩
    else
      let v := q * 10 ^ (b.scale - a.scale)
      if v < mantLimit then .ok ⟨neg, v, 0⟩ else .error .overflow
  else
    match fitND (a.mant * 10 ^ b.scale) (b.mant * 10 ^ a.scale) 28 with
    | .error e => .error e
    | .ok (m, s) =>
      let (m, s) := stripZeros m s
      .ok ⟨neg, m, s⟩

/-- `a % b`: exact, with the dividend's sign. (x86-64 .NET additionally throws on some inputs:
    see the `%` decision in the decimal research; this model is the exact remainder.) -/
def rem (a b : Dec) : Except DecError Dec :=
  if b.mant = 0 then .error .divideByZero else
  if a.mant = 0 then .ok a else
  let s := Max.max a.scale b.scale
  let x := a.mant * 10 ^ (s - a.scale)
  let y := b.mant * 10 ^ (s - b.scale)
  if x < y then .ok a else .ok ⟨a.neg, x % y, s⟩

/-- `CompareTo`: by value. -/
def cmp (a b : Dec) : Int :=
  if a.units < b.units then -1 else if a.units = b.units then 0 else 1

/-- `decimal.Max` / `Math.Max`: when the values are equal, which *representation* is returned matters. -/
def max (a b : Dec) : Dec := if cmp a b ≥ 0 then a else b
def min (a b : Dec) : Dec := if cmp a b < 0 then a else b

/-- Explicit conversion to an integer type truncates toward zero; overflow throws. -/
def toIntTrunc (d : Dec) (lo hi : Int) : Except DecError Int :=
  let t := truncate d
  let v : Int := if t.neg then -(t.mant : Int) else t.mant
  if lo ≤ v ∧ v ≤ hi then .ok v else .error .overflow

end Dec
end LeanVerify
