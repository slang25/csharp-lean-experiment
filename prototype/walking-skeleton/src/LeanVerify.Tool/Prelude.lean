/-! LeanVerify prelude (walking-skeleton phase 2). Hand-written, trusted. -/
namespace LeanVerify

inductive FaultKind where
  | overflow | divideByZero | switchNoMatch | precondition
  deriving Repr, DecidableEq

/-- A C# exception (or a violated callee precondition), tagged with the throw site. -/
structure Fault where
  kind : FaultKind
  site : Nat
  deriving Repr, DecidableEq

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

end LeanVerify

/-- Termination goals: the callee's ghost precondition is in scope; move to `Int` and `grind`. -/
macro "lv_decreasing" : tactic => `(tactic| (
  all_goals (try simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at *)
  all_goals (try simp only [Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt, Int32.toInt_add, Int32.toInt_sub] at *)
  all_goals grind))

/-- Generic automation for generated obligations: unfold, split every `if`/`match`,
    move fixed-width facts to `Int`, and finish with `grind`. -/
macro "lv_auto" : tactic => `(tactic| (
  try simp only [LeanVerify.fault, LeanVerify.callWithPre_ok, LeanVerify.callWithPre_error, LeanVerify.I32.checkedAdd, LeanVerify.I32.checkedSub,
    LeanVerify.I32.checkedMul, LeanVerify.I32.div, LeanVerify.I32.rem,
    bind, Except.bind, pure, Except.pure] at *
  repeat' split <;> (try split at *)
  all_goals (try simp_all)
  all_goals (try subst_vars)
  all_goals (try simp only [Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt, Int32.toInt_add, Int32.toInt_sub,
    Int32.toInt_mul, Int32.toInt_div] at *)
  all_goals grind [BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.smulOverflow]))
