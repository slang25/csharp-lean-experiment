/-! Toolchain smoke test: an Int32 `clamp` like the walking skeleton's, with
    its postcondition discharged by core automation (no Mathlib). -/

def clamp (x lo hi : Int32) : Int32 :=
  if x < lo then lo else if x > hi then hi else x

#eval clamp 5 0 3      -- 3
#eval clamp (-7) 0 3   -- 0

/-- Postcondition: `lo ≤ hi → lo ≤ clamp x lo hi ≤ hi`. -/
theorem clamp_bounds (x lo hi : Int32) (h : lo ≤ hi) :
    lo ≤ clamp x lo hi ∧ clamp x lo hi ≤ hi := by
  unfold clamp
  split <;> (try split) <;> grind

/-- `omega` over the `Int` view, after `simp` moves Int32 order into `toInt`. -/
theorem clamp_bounds_omega (x lo hi : Int32) (h : lo ≤ hi) :
    lo.toInt ≤ (clamp x lo hi).toInt ∧ (clamp x lo hi).toInt ≤ hi.toInt := by
  unfold clamp
  simp only [Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt] at *
  split <;> (try split) <;> omega
#print axioms clamp_bounds
#print axioms clamp_bounds_omega
