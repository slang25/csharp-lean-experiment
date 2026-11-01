import LeanVerify.Decimal
import LeanVerify.DecimalLemmas

/-! LeanVerify prelude (walking-skeleton phase 2). Hand-written, trusted. -/
namespace LeanVerify

inductive FaultKind where
  | overflow | divideByZero | switchNoMatch | precondition
  /-- An explicit `throw` in the C# (a guard clause): intentional, so no proof obligation. -/
  | thrown
  /-- Strict mode only: unchecked arithmetic that silently wrapped (not an exception in C#). -/
  | wrap
  /-- A constructed value broke its type's invariant (a ghost check: never an exception in C#). -/
  | invariant
  deriving Repr, DecidableEq, Inhabited

/-- A C# exception (or a violated callee precondition), tagged with the throw site. -/
structure Fault where
  kind : FaultKind
  site : Nat
  deriving Repr, DecidableEq, Inhabited

abbrev Result (α : Type) := Except Fault α

@[inline] def fault {α} (kind : FaultKind) (site : Nat) : Result α := .error ⟨kind, site⟩

/-- Call a method whose `Contract.Requires` is `pre`. A violated precondition is a ghost fault
    at the call site: it never happens at runtime because a proof obligation rules it out. -/
@[inline] def callWithPre {α} (pre : Result Bool) (site : Nat) (call : pre = .ok true → Result α) : Result α :=
  match pre, call with
  | .ok true, call => call rfl
  | .ok false, _ => fault .precondition site
  | .error e, _ => .error e

@[simp] theorem callWithPre_ok {α} (b : Bool) (site : Nat) (call : Except.ok b = .ok true → Result α) :
    callWithPre (.ok b) site call = if h : b = true then call (by rw [h]) else fault .precondition site := by
  cases b <;> rfl
@[simp] theorem callWithPre_error {α} (e : Fault) (site : Nat) (call : Except.error e = .ok true → Result α) :
    callWithPre (.error e) site call = .error e := rfl

/-- Widening `int` → `long` preserves the value (C# implicit conversion). -/
theorem Int64.ofInt_toInt_of_Int32 (x : Int32) : (Int64.ofInt x.toInt).toInt = x.toInt := by
  have h1 := Int32.toInt_lt x; have h2 := Int32.le_toInt x
  rw [Int64.toInt_ofInt]; apply Int.bmod_eq_of_le <;> simp at * <;> omega
theorem signExtend32_64 (x : BitVec 32) : (BitVec.signExtend 64 x).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)
attribute [grind =] Int64.ofInt_toInt_of_Int32 signExtend32_64 Int32.toInt_toBitVec

/-- Ghost check after constructing a value whose type has an invariant. -/
@[inline] def checkInv (ok : Result Bool) (site : Nat) : Result Unit :=
  match ok with
  | .ok true => pure ()
  | .ok false => fault .invariant site
  | .error e => .error e

namespace I32
@[inline] def checkedAdd (a b : Int32) (site : Nat) : Result Int32 :=
  if BitVec.saddOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a + b)
@[inline] def checkedSub (a b : Int32) (site : Nat) : Result Int32 :=
  if BitVec.ssubOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a - b)
@[inline] def checkedMul (a b : Int32) (site : Nat) : Result Int32 :=
  if BitVec.smulOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a * b)
/-- C# `/`: throws on zero, and .NET throws on `MinValue / -1` even when unchecked. -/
@[inline] def div (a b : Int32) (site : Nat) : Result Int32 :=
  if b = 0 then fault .divideByZero site
  else if a = Int32.minValue ∧ b = -1 then fault .overflow site
  else pure (a / b)
@[inline] def rem (a b : Int32) (site : Nat) : Result Int32 :=
  if b = 0 then fault .divideByZero site
  else if a = Int32.minValue ∧ b = -1 then fault .overflow site
  else pure (a % b)
end I32

namespace I32
@[inline] def wrapAdd (a b : Int32) (site : Nat) : Result Int32 :=
  if BitVec.saddOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a + b)
@[inline] def wrapSub (a b : Int32) (site : Nat) : Result Int32 :=
  if BitVec.ssubOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a - b)
@[inline] def wrapMul (a b : Int32) (site : Nat) : Result Int32 :=
  if BitVec.smulOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a * b)
@[inline] def checkedNeg (a : Int32) (site : Nat) : Result Int32 :=
  if a = Int32.minValue then fault .overflow site else pure (-a)
@[inline] def wrapNeg (a : Int32) (site : Nat) : Result Int32 :=
  if a = Int32.minValue then fault .wrap site else pure (-a)
/-- `Math.Abs`: throws OverflowException on int.MinValue. -/
@[inline] def abs (a : Int32) (site : Nat) : Result Int32 :=
  if a = Int32.minValue then fault .overflow site else pure (if a < 0 then -a else a)
@[inline] def ofIntChecked (v : Int) (site : Nat) : Result Int32 :=
  if -(2 ^ 31) ≤ v ∧ v < 2 ^ 31 then pure (Int32.ofInt v) else fault .overflow site
@[inline] def ofIntWrapChecked (v : Int) (site : Nat) : Result Int32 :=
  if -(2 ^ 31) ≤ v ∧ v < 2 ^ 31 then pure (Int32.ofInt v) else fault .wrap site
end I32

namespace I64
@[inline] def checkedAdd (a b : Int64) (site : Nat) : Result Int64 :=
  if BitVec.saddOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a + b)
@[inline] def checkedSub (a b : Int64) (site : Nat) : Result Int64 :=
  if BitVec.ssubOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a - b)
@[inline] def checkedMul (a b : Int64) (site : Nat) : Result Int64 :=
  if BitVec.smulOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a * b)
@[inline] def wrapAdd (a b : Int64) (site : Nat) : Result Int64 :=
  if BitVec.saddOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a + b)
@[inline] def wrapSub (a b : Int64) (site : Nat) : Result Int64 :=
  if BitVec.ssubOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a - b)
@[inline] def wrapMul (a b : Int64) (site : Nat) : Result Int64 :=
  if BitVec.smulOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a * b)
@[inline] def div (a b : Int64) (site : Nat) : Result Int64 :=
  if b = 0 then fault .divideByZero site
  else if a = Int64.minValue ∧ b = -1 then fault .overflow site
  else pure (a / b)
@[inline] def rem (a b : Int64) (site : Nat) : Result Int64 :=
  if b = 0 then fault .divideByZero site
  else if a = Int64.minValue ∧ b = -1 then fault .overflow site
  else pure (a % b)
@[inline] def checkedNeg (a : Int64) (site : Nat) : Result Int64 :=
  if a = Int64.minValue then fault .overflow site else pure (-a)
@[inline] def wrapNeg (a : Int64) (site : Nat) : Result Int64 :=
  if a = Int64.minValue then fault .wrap site else pure (-a)
/-- `Math.Abs`: throws OverflowException on MinValue. -/
@[inline] def abs (a : Int64) (site : Nat) : Result Int64 :=
  if a = Int64.minValue then fault .overflow site else pure (if a < 0 then -a else a)
/-- Checked narrowing/conversion from the exact integer value. -/
@[inline] def ofIntChecked (v : Int) (site : Nat) : Result Int64 :=
  if -(2 ^ 63) ≤ v ∧ v < 2 ^ 63 then pure (Int64.ofInt v) else fault .overflow site
@[inline] def ofIntWrapChecked (v : Int) (site : Nat) : Result Int64 :=
  if -(2 ^ 63) ≤ v ∧ v < 2 ^ 63 then pure (Int64.ofInt v) else fault .wrap site
end I64

namespace U32
@[inline] def checkedAdd (a b : UInt32) (site : Nat) : Result UInt32 :=
  if BitVec.uaddOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a + b)
@[inline] def checkedSub (a b : UInt32) (site : Nat) : Result UInt32 :=
  if BitVec.usubOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a - b)
@[inline] def checkedMul (a b : UInt32) (site : Nat) : Result UInt32 :=
  if BitVec.umulOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a * b)
@[inline] def wrapAdd (a b : UInt32) (site : Nat) : Result UInt32 :=
  if BitVec.uaddOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a + b)
@[inline] def wrapSub (a b : UInt32) (site : Nat) : Result UInt32 :=
  if BitVec.usubOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a - b)
@[inline] def wrapMul (a b : UInt32) (site : Nat) : Result UInt32 :=
  if BitVec.umulOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a * b)
@[inline] def div (a b : UInt32) (site : Nat) : Result UInt32 :=
  if b = 0 then fault .divideByZero site else pure (a / b)
@[inline] def rem (a b : UInt32) (site : Nat) : Result UInt32 :=
  if b = 0 then fault .divideByZero site else pure (a % b)
/-- Checked narrowing/conversion from the exact integer value. -/
@[inline] def ofIntChecked (v : Int) (site : Nat) : Result UInt32 :=
  if 0 ≤ v ∧ v < 2 ^ 32 then pure (UInt32.ofInt v) else fault .overflow site
@[inline] def ofIntWrapChecked (v : Int) (site : Nat) : Result UInt32 :=
  if 0 ≤ v ∧ v < 2 ^ 32 then pure (UInt32.ofInt v) else fault .wrap site
end U32

namespace U64
@[inline] def checkedAdd (a b : UInt64) (site : Nat) : Result UInt64 :=
  if BitVec.uaddOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a + b)
@[inline] def checkedSub (a b : UInt64) (site : Nat) : Result UInt64 :=
  if BitVec.usubOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a - b)
@[inline] def checkedMul (a b : UInt64) (site : Nat) : Result UInt64 :=
  if BitVec.umulOverflow a.toBitVec b.toBitVec then fault .overflow site else pure (a * b)
@[inline] def wrapAdd (a b : UInt64) (site : Nat) : Result UInt64 :=
  if BitVec.uaddOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a + b)
@[inline] def wrapSub (a b : UInt64) (site : Nat) : Result UInt64 :=
  if BitVec.usubOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a - b)
@[inline] def wrapMul (a b : UInt64) (site : Nat) : Result UInt64 :=
  if BitVec.umulOverflow a.toBitVec b.toBitVec then fault .wrap site else pure (a * b)
@[inline] def div (a b : UInt64) (site : Nat) : Result UInt64 :=
  if b = 0 then fault .divideByZero site else pure (a / b)
@[inline] def rem (a b : UInt64) (site : Nat) : Result UInt64 :=
  if b = 0 then fault .divideByZero site else pure (a % b)
/-- Checked narrowing/conversion from the exact integer value. -/
@[inline] def ofIntChecked (v : Int) (site : Nat) : Result UInt64 :=
  if 0 ≤ v ∧ v < 2 ^ 64 then pure (UInt64.ofInt v) else fault .overflow site
@[inline] def ofIntWrapChecked (v : Int) (site : Nat) : Result UInt64 :=
  if 0 ≤ v ∧ v < 2 ^ 64 then pure (UInt64.ofInt v) else fault .wrap site
end U64

namespace I16
/-- `Math.Abs`: throws OverflowException on short.MinValue. -/
@[inline] def abs (a : Int16) (site : Nat) : Result Int16 :=
  if a = Int16.minValue then fault .overflow site else pure (if a < 0 then -a else a)
@[inline] def ofIntChecked (v : Int) (site : Nat) : Result Int16 :=
  if -(2 ^ 15) ≤ v ∧ v < 2 ^ 15 then pure (Int16.ofInt v) else fault .overflow site
@[inline] def ofIntWrapChecked (v : Int) (site : Nat) : Result Int16 :=
  if -(2 ^ 15) ≤ v ∧ v < 2 ^ 15 then pure (Int16.ofInt v) else fault .wrap site
end I16

namespace U16
@[inline] def ofIntChecked (v : Int) (site : Nat) : Result UInt16 :=
  if 0 ≤ v ∧ v < 2 ^ 16 then pure (UInt16.ofInt v) else fault .overflow site
@[inline] def ofIntWrapChecked (v : Int) (site : Nat) : Result UInt16 :=
  if 0 ≤ v ∧ v < 2 ^ 16 then pure (UInt16.ofInt v) else fault .wrap site
end U16

namespace I8
/-- `Math.Abs`: throws OverflowException on sbyte.MinValue. -/
@[inline] def abs (a : Int8) (site : Nat) : Result Int8 :=
  if a = Int8.minValue then fault .overflow site else pure (if a < 0 then -a else a)
@[inline] def ofIntChecked (v : Int) (site : Nat) : Result Int8 :=
  if -(2 ^ 7) ≤ v ∧ v < 2 ^ 7 then pure (Int8.ofInt v) else fault .overflow site
@[inline] def ofIntWrapChecked (v : Int) (site : Nat) : Result Int8 :=
  if -(2 ^ 7) ≤ v ∧ v < 2 ^ 7 then pure (Int8.ofInt v) else fault .wrap site
end I8

namespace U8
@[inline] def ofIntChecked (v : Int) (site : Nat) : Result UInt8 :=
  if 0 ≤ v ∧ v < 2 ^ 8 then pure (UInt8.ofInt v) else fault .overflow site
@[inline] def ofIntWrapChecked (v : Int) (site : Nat) : Result UInt8 :=
  if 0 ≤ v ∧ v < 2 ^ 8 then pure (UInt8.ofInt v) else fault .wrap site
end U8

-- `decimal` operations as fault sites. Decimal arithmetic always throws on overflow in .NET,
-- whether or not the code is in a `checked` context.
namespace D
@[inline] def lift (r : Except DecError Dec) (site : Nat) : Result Dec :=
  match r with
  | .ok d => pure d
  | .error .overflow => fault .overflow site
  | .error .divideByZero => fault .divideByZero site
@[inline] def add (a b : Dec) (site : Nat) : Result Dec := lift (Dec.add a b) site
@[inline] def sub (a b : Dec) (site : Nat) : Result Dec := lift (Dec.sub a b) site
@[inline] def mul (a b : Dec) (site : Nat) : Result Dec := lift (Dec.mul a b) site
@[inline] def div (a b : Dec) (site : Nat) : Result Dec := lift (Dec.div a b) site
@[inline] def rem (a b : Dec) (site : Nat) : Result Dec := lift (Dec.rem a b) site
@[inline] def toInt32 (d : Dec) (site : Nat) : Result Int32 :=
  match Dec.toIntTrunc d (-2147483648) 2147483647 with
  | .ok v => pure (Int32.ofInt v)
  | .error _ => fault .overflow site
@[inline] def toInt64 (d : Dec) (site : Nat) : Result Int64 :=
  match Dec.toIntTrunc d (-9223372036854775808) 9223372036854775807 with
  | .ok v => pure (Int64.ofInt v)
  | .error _ => fault .overflow site
end D

end LeanVerify

/-- Termination goals: the callee's ghost precondition is in scope; move to `Int` and `grind`. -/
macro "lv_decreasing" : tactic => `(tactic| (
  all_goals (try simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at *)
  all_goals (try simp only [Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt, Int32.toInt_add, Int32.toInt_sub] at *)
  all_goals grind))

/-- Generic automation for generated obligations: unfold, split every `if`/`match`, move fixed-width
    facts to `Int`, and finish with `grind`. Decimal facts are stated over `Dec.units` (an exact Int);
    the decimal lemmas in `LeanVerify.DecimalLemmas` are registered with `grind` via `grind_pattern`. -/
macro "lv_auto" : tactic => `(tactic| (
  try simp only [LeanVerify.fault, LeanVerify.callWithPre_ok, LeanVerify.callWithPre_error, LeanVerify.I32.checkedAdd, LeanVerify.I32.checkedSub,
    LeanVerify.I8.abs, LeanVerify.I16.abs, LeanVerify.I32.abs, LeanVerify.I32.checkedAdd, LeanVerify.I32.checkedMul, LeanVerify.I32.checkedNeg, LeanVerify.I32.checkedSub, LeanVerify.I32.div, LeanVerify.I32.ofIntChecked, LeanVerify.I32.ofIntWrapChecked, LeanVerify.I32.rem, LeanVerify.I32.wrapAdd, LeanVerify.I32.wrapMul, LeanVerify.I32.wrapNeg, LeanVerify.I32.wrapSub, LeanVerify.I64.abs, LeanVerify.I64.checkedAdd, LeanVerify.I64.checkedMul, LeanVerify.I64.checkedNeg, LeanVerify.I64.checkedSub, LeanVerify.I64.div, LeanVerify.I64.ofIntChecked, LeanVerify.I64.ofIntWrapChecked, LeanVerify.I64.rem, LeanVerify.I64.wrapAdd, LeanVerify.I64.wrapMul, LeanVerify.I64.wrapNeg, LeanVerify.I64.wrapSub, LeanVerify.U32.checkedAdd, LeanVerify.U32.checkedMul, LeanVerify.U32.checkedSub, LeanVerify.U32.div, LeanVerify.U32.ofIntChecked, LeanVerify.U32.ofIntWrapChecked, LeanVerify.U32.rem, LeanVerify.U32.wrapAdd, LeanVerify.U32.wrapMul, LeanVerify.U32.wrapSub, LeanVerify.U64.checkedAdd, LeanVerify.U64.checkedMul, LeanVerify.U64.checkedSub, LeanVerify.U64.div, LeanVerify.U64.ofIntChecked, LeanVerify.U64.ofIntWrapChecked, LeanVerify.U64.rem, LeanVerify.U64.wrapAdd, LeanVerify.U64.wrapMul, LeanVerify.U64.wrapSub,
    LeanVerify.checkInv, LeanVerify.I16.ofIntChecked, LeanVerify.U16.ofIntChecked, LeanVerify.I8.ofIntChecked, LeanVerify.U8.ofIntChecked,
    LeanVerify.D.lift, LeanVerify.D.add, LeanVerify.D.sub, LeanVerify.D.mul, LeanVerify.D.div, LeanVerify.D.rem, LeanVerify.D.toInt32, LeanVerify.D.toInt64,
    LeanVerify.Dec.units_lit_pos, LeanVerify.Dec.units_lit_neg, LeanVerify.Dec.round_round, LeanVerify.Dec.units_negate,
    LeanVerify.Dec.units_max, LeanVerify.Dec.units_min,
    bind, Except.bind, pure, Except.pure] at *
  repeat' (first | split | split at *)
  all_goals (try simp_all)
  all_goals (try subst_vars)
  all_goals (try simp only [LeanVerify.Dec.round_round, LeanVerify.Dec.units_lit_pos, LeanVerify.Dec.units_lit_neg,
    LeanVerify.Dec.units_negate, LeanVerify.Dec.units_max, LeanVerify.Dec.units_min] at *)
  all_goals (try simp only [Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt, Int32.toInt_add, Int32.toInt_sub,
    Int32.toInt_mul, Int32.toInt_div, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, Int64.toInt_add, Int64.toInt_sub,
    Int64.toInt_mul, Int64.toInt_div] at *)
  all_goals grind [BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.smulOverflow,
    BitVec.uaddOverflow, BitVec.usubOverflow, BitVec.umulOverflow]))
