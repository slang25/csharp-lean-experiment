import LeanVerify.DecimalLemmas
open LeanVerify
-- Hand proof that Fix64 → decimal cannot throw: every long is a valid decimal, and the divisor (2^32) has magnitude ≥ 1.
theorem ofInt64_mant' (i : Int64) : (Dec.ofInt64 i).mant < 2 ^ 96 := by
  unfold Dec.ofInt64 Dec.ofInt; simp only
  have h1 : i.toInt < 9223372036854775808 := by simpa using Int64.toInt_lt i
  have h2 : -9223372036854775808 ≤ i.toInt := by simpa using Int64.le_toInt i
  have : i.toInt.natAbs < 9223372036854775809 := by omega
  show i.toInt.natAbs < 2 ^ 96
  exact Nat.lt_trans this (by decide)

theorem fix64_toDecimal_never_throws (v : Int64) (e : DecError) :
    Dec.div (Dec.ofInt64 v) (Dec.lit false 4294967296 0) ≠ .error e := fun h =>
  Dec.div_ne_error _ _ e h (ofInt64_mant' v) (by simp [Dec.lit])
#print axioms fix64_toDecimal_never_throws
