import LeanVerify.Decimal

/-! Proven facts about the decimal model (no `sorry`, no axioms beyond Lean's standard three).
    `lv_auto` uses them to reason about decimal code in terms of `Dec.units`, an exact integer. -/
namespace LeanVerify.Dec

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem divPow10Round_bounds (m : Rounding) (neg : Bool) (n k : Nat) :
    n / 10^k ≤ divPow10Round m neg n k ∧ divPow10Round m neg n k ≤ n / 10^k + 1 := by
  unfold divPow10Round
  generalize 10^k = P
  cases m <;> dsimp only <;> split <;> (try split) <;> omega

/-- Half-even and half-away rounding are within half a step. -/
theorem divPow10Round_near (m : Rounding) (hm : m = .toEven ∨ m = .awayFromZero) (neg : Bool) (n k : Nat) :
    2 * n ≤ 2 * (divPow10Round m neg n k * 10^k) + 10^k ∧ 2 * (divPow10Round m neg n k * 10^k) ≤ 2 * n + 10^k := by
  have hp : 0 < 10^k := Nat.pow_pos (by omega)
  have hdm := Nat.div_add_mod n (10^k)
  have hlt := Nat.mod_lt n hp
  unfold divPow10Round
  dsimp only
  generalize 10^k = P at *
  generalize n / P = q at *
  generalize n % P = r at *
  rcases hm with rfl | rfl <;> dsimp only <;> split <;> (try split) <;> (constructor <;> grind)

theorem round_scale_le' (d : Dec) (n : Nat) (m : Rounding) : (round d n m).scale ≤ n ∨ (round d n m) = d := by
  unfold round roundTo; split <;> simp_all

theorem units_mk (neg : Bool) (m s : Nat) :
    (Dec.mk neg m s).units = if neg then -((m * 10 ^ (28 - s) : Nat) : Int) else ((m * 10 ^ (28 - s) : Nat) : Int) := by
  rfl

theorem round_units_near (d : Dec) (n : Nat) (m : Rounding) (hm : m = .toEven ∨ m = .awayFromZero)
    (hd : d.scale ≤ 28) (hn : n ≤ 28) :
    2 * (round d n m).units ≤ 2 * d.units + 10 ^ (28 - n) ∧ 2 * d.units ≤ 2 * (round d n m).units + 10 ^ (28 - n) := by
  have hpos : (0 : Int) ≤ 10 ^ (28 - n) := Int.pow_nonneg (by decide)
  unfold round roundTo
  split
  · omega
  · rename_i hlt
    have hk : 28 - n = (d.scale - n) + (28 - d.scale) := by omega
    have hnear := divPow10Round_near m hm d.neg d.mant (d.scale - n)
    generalize divPow10Round m d.neg d.mant (d.scale - n) = r at *
    rw [units_mk, units]
    simp only [hk, Nat.pow_add, Int.pow_add]
    have hP : ((10 ^ (d.scale - n) : Nat) : Int) = (10 : Int) ^ (d.scale - n) := by push_cast; rfl
    have hQ : ((10 ^ (28 - d.scale) : Nat) : Int) = (10 : Int) ^ (28 - d.scale) := by push_cast; rfl
    generalize hPd : 10 ^ (d.scale - n) = P at *
    generalize hQd : 10 ^ (28 - d.scale) = Q at *
    have h1 := Nat.mul_le_mul_right Q hnear.1
    have h2 := Nat.mul_le_mul_right Q hnear.2
    rw [← hP, ← hQ]
    cases d.neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast at h1 h2 ⊢ <;> (constructor <;> grind)

theorem units_nonneg_iff (d : Dec) : 0 ≤ d.units ↔ d.neg = false ∨ d.mant = 0 := by
  have hp : 0 < 10 ^ (28 - d.scale) := Nat.pow_pos (by omega)
  unfold units
  generalize 10 ^ (28 - d.scale) = P at *
  cases d.neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, true_or]
  · simp only [iff_true]; exact Int.natCast_nonneg _
  · constructor
    · intro h
      have h0 : d.mant * P = 0 := by omega
      rcases Nat.mul_eq_zero.mp h0 with h | h <;> simp_all
    · intro h; rcases h with h | h
      · cases h
      · simp [h]

theorem round_nonneg (d : Dec) (n : Nat) (m : Rounding) (h : 0 ≤ d.units) : 0 ≤ (round d n m).units := by
  rw [units_nonneg_iff] at h ⊢
  unfold round roundTo; split
  · exact h
  · rcases h with h | h
    · left; exact h
    · right; simp only [h]; unfold divPow10Round; simp

theorem units_negate (d : Dec) : (negate d).units = -d.units := by
  unfold negate units; cases d.neg <;> simp

theorem units_ofInt (i : Int) : (ofInt i).units = i * 10 ^ 28 := by
  unfold ofInt units; by_cases h : i < 0 <;> simp [h] <;> omega

theorem divPow10Round_exact (m : Rounding) (neg : Bool) (n k : Nat) (h : 10 ^ k ∣ n) :
    divPow10Round m neg n k = n / 10 ^ k := by
  unfold divPow10Round
  have : n % 10 ^ k = 0 := Nat.mod_eq_zero_of_dvd h
  simp [this]

/-- The search in `fit` succeeds exactly (no digit actually lost) as long as only zero digits need dropping. -/
theorem fit_go_exact (neg : Bool) (n s k fuel t : Nat)
    (hk : k ≤ t) (ht : t ≤ s) (hdiv : 10 ^ t ∣ n) (hfit : n / 10 ^ t < 2 ^ 96) (hst : s - t ≤ 28)
    (hfuel : t - k < fuel) :
    ∃ k', k ≤ k' ∧ k' ≤ t ∧ s - k' ≤ 28 ∧ n / 10 ^ k' < 2 ^ 96 ∧
      fit.go neg n s k fuel = .ok ⟨neg, n / 10 ^ k', s - k'⟩ := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    unfold fit.go
    have hk' : 10 ^ k ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 10 hk) hdiv
    rw [if_pos (by omega), divPow10Round_exact _ _ _ _ hk']
    by_cases hc : s - k ≤ 28 ∧ n / 10 ^ k < mantLimit
    · rw [if_pos hc]; exact ⟨k, Nat.le_refl _, hk, hc.1, hc.2, rfl⟩
    · rw [if_neg hc]
      have hkt : k < t := by
        rcases Nat.lt_or_ge k t with h | h
        · exact h
        · exfalso; apply hc; have : k = t := by omega
          subst this; exact ⟨hst, by unfold mantLimit; exact hfit⟩
      obtain ⟨k', h1, h2, h3, h4, h5⟩ := ih (k + 1) (by omega) (by omega)
      exact ⟨k', by omega, h2, h3, h4, h5⟩

theorem fit_exact (neg : Bool) (n s t : Nat)
    (ht : t ≤ s) (hdiv : 10 ^ t ∣ n) (hfit : n / 10 ^ t < 2 ^ 96) (hst : s - t ≤ 28) :
    ∃ d, fit neg n s = .ok d ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 ∧
      d.units * 10 ^ s = (if neg then -(n : Int) else n) * 10 ^ 28 := by
  obtain ⟨k', h1, h2, h3, h4, h5⟩ := fit_go_exact neg n s 0 (s + 30) t (Nat.zero_le _) ht hdiv hfit hst (by omega)
  refine ⟨_, h5, by simp; omega, by simpa using h4, ?_⟩
  · have hk : 10 ^ k' ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 10 h2) hdiv
    have hmul : n / 10 ^ k' * 10 ^ k' = n := Nat.div_mul_cancel hk
    have he : 28 - (s - k') + s = 28 + k' := by omega
    unfold units
    simp only
    have key : ((n / 10 ^ k' * 10 ^ (28 - (s - k')) : Nat) : Int) * 10 ^ s = (n : Int) * 10 ^ 28 := by
      have : (n / 10 ^ k' * 10 ^ (28 - (s - k'))) * 10 ^ s = n * 10 ^ 28 := by
        rw [Nat.mul_assoc, ← Nat.pow_add, he, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm, hmul]
      exact_mod_cast this
    cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

theorem aligned_units (d : Dec) (s : Nat) (h1 : d.scale ≤ s) (h2 : s ≤ 28) :
    aligned d s * 10 ^ (28 - s) = d.units := by
  unfold aligned units
  have he : s - d.scale + (28 - s) = 28 - d.scale := by omega
  have key : ((d.mant * 10 ^ (s - d.scale) : Nat) : Int) * 10 ^ (28 - s) = ((d.mant * 10 ^ (28 - d.scale) : Nat) : Int) := by
    have : d.mant * 10 ^ (s - d.scale) * 10 ^ (28 - s) = d.mant * 10 ^ (28 - d.scale) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, he]
    exact_mod_cast this
  cases d.neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

/-- The common core of `+`/`-`: fitting an exact sum `c` (at scale `S`) is exact when the value
    has at most `j` decimals and fits at scale `j`. -/
theorem fit_sum_exact (neg : Bool) (S : Nat) (c U : Int) (hS28 : S ≤ 28) (hsum : c * 10 ^ (28 - S) = U)
    (hneg : c ≠ 0 → neg = decide (c < 0)) (j : Nat) (hj : j ≤ 28)
    (hdiv : (10 : Int) ^ (28 - j) ∣ U)
    (hlo : -(2 ^ 96 * 10 ^ (28 - j)) < U) (hhi : U < 2 ^ 96 * 10 ^ (28 - j)) :
    ∃ d, fit neg c.natAbs S = .ok d ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 ∧ d.units = U := by
  have hP : (0 : Int) < 10 ^ (28 - S) := Int.pow_pos (by decide)
  -- choose how many digits fit takes off
  obtain ⟨t, ht, hdivt, hfitt, hst⟩ : ∃ t, t ≤ S ∧ 10 ^ t ∣ c.natAbs ∧ c.natAbs / 10 ^ t < 2 ^ 96 ∧ S - t ≤ 28 := by
    by_cases hjS : j ≤ S
    · refine ⟨S - j, by omega, ?_, ?_, by omega⟩
      · have h28 : (10 : Int) ^ (28 - j) = 10 ^ (S - j) * 10 ^ (28 - S) := by rw [← Int.pow_add]; congr 1; omega
        rw [← hsum, h28] at hdiv
        have := Int.dvd_of_mul_dvd_mul_right (Int.ne_of_gt hP) hdiv
        exact Int.natAbs_dvd_natAbs.mpr (by simpa using this)
      · have h28 : (2 : Int) ^ 96 * 10 ^ (28 - j) = 2 ^ 96 * 10 ^ (S - j) * 10 ^ (28 - S) := by
          rw [Int.mul_assoc, ← Int.pow_add]; congr 2; omega
        rw [h28, ← hsum] at hhi hlo
        have h1 : c < 2 ^ 96 * 10 ^ (S - j) := Int.lt_of_mul_lt_mul_right hhi (Int.le_of_lt hP)
        have h2 : -(2 ^ 96 * 10 ^ (S - j)) < c := by
          have : (-(2 ^ 96 * 10 ^ (S - j))) * 10 ^ (28 - S) < c * 10 ^ (28 - S) := by rw [Int.neg_mul]; exact hlo
          exact Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hP)
        have hcast : ((10 ^ (S - j) : Nat) : Int) = (10 : Int) ^ (S - j) := by push_cast; rfl
        have : c.natAbs < 2 ^ 96 * 10 ^ (S - j) := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    · refine ⟨0, by omega, by simp, ?_, by omega⟩
      have hle : (10 : Int) ^ (28 - j) ≤ 10 ^ (28 - S) := by
        have := Nat.pow_le_pow_right (n := 10) (by omega) (show 28 - j ≤ 28 - S by omega)
        exact_mod_cast this
      have hhi' : c * 10 ^ (28 - S) < 2 ^ 96 * 10 ^ (28 - S) := by
        rw [hsum]; exact Int.lt_of_lt_of_le hhi (Int.mul_le_mul_of_nonneg_left hle (by decide))
      have hlo' : -(2 ^ 96) * 10 ^ (28 - S) < c * 10 ^ (28 - S) := by
        rw [hsum, Int.neg_mul]; exact Int.lt_of_le_of_lt (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left hle (by decide))) hlo
      have h1 := Int.lt_of_mul_lt_mul_right hhi' (Int.le_of_lt hP)
      have h2 := Int.lt_of_mul_lt_mul_right hlo' (Int.le_of_lt hP)
      simp; omega
  obtain ⟨d, hd, hd1, hd2, hd3⟩ := fit_exact neg c.natAbs S t ht hdivt hfitt hst
  refine ⟨d, hd, hd1, hd2, ?_⟩
  -- d.units * 10^S = c * 10^28 = U * 10^S
  have hsign : (if neg = true then -(c.natAbs : Int) else c.natAbs) = c := by
    by_cases hc0 : c = 0
    · subst hc0; cases neg <;> simp
    · rw [hneg hc0]; by_cases h : c < 0 <;> simp [h] <;> omega
  rw [hsign] at hd3
  have h10 : (10 : Int) ^ 28 = 10 ^ (28 - S) * 10 ^ S := by rw [← Int.pow_add]; congr 1; omega
  rw [h10, ← Int.mul_assoc, hsum] at hd3
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.pow_pos (by decide))) hd3


theorem units_of_mant_zero (d : Dec) (h : d.mant = 0) : d.units = 0 := by
  unfold units; simp [h]

theorem add_exact (a b : Dec) (j : Nat) (hj : j ≤ 28) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28)
    (ham : a.mant < 2 ^ 96) (hbm : b.mant < 2 ^ 96)
    (hdiv : (10 : Int) ^ (28 - j) ∣ a.units + b.units)
    (hlo : -(2 ^ 96 * 10 ^ (28 - j)) < a.units + b.units) (hhi : a.units + b.units < 2 ^ 96 * 10 ^ (28 - j)) :
    ∃ d, Dec.add a b = .ok d ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 ∧ d.units = a.units + b.units := by
  unfold Dec.add
  split
  · rename_i heq
    have hca := aligned_units a a.scale (Nat.le_refl _) ha
    have hcb := aligned_units b a.scale (by omega) ha
    exact fit_sum_exact _ a.scale _ _ ha (by rw [Int.add_mul, hca, hcb]) (by intro h; simp [h]) j hj hdiv hlo hhi
  · rename_i hne
    by_cases hlt : a.scale < b.scale
    · simp only [hlt, ↓reduceIte]
      by_cases hz : a.mant = 0
      · simp only [hz, ↓reduceIte]
        refine ⟨b, rfl, hb, hbm, ?_⟩
        rw [units_of_mant_zero a hz]; omega
      · simp only [hz, ↓reduceIte]
        have hca := aligned_units a b.scale (by omega) hb
        have hcb := aligned_units b b.scale (Nat.le_refl _) hb
        exact fit_sum_exact _ b.scale _ _ hb (by rw [Int.add_mul, hca, hcb]) (by intro h; simp [h]) j hj hdiv hlo hhi
    · simp only [hlt, ↓reduceIte]
      by_cases hz : b.mant = 0
      · simp only [hz, ↓reduceIte]
        refine ⟨a, rfl, ha, ham, ?_⟩
        rw [units_of_mant_zero b hz]; omega
      · simp only [hz, ↓reduceIte]
        have hca := aligned_units a a.scale (Nat.le_refl _) ha
        have hcb := aligned_units b a.scale (by omega) ha
        exact fit_sum_exact _ a.scale _ (a.units + b.units) ha (by rw [Int.add_mul, hca, hcb]; omega) (by intro h; simp [h]) j hj hdiv hlo hhi

theorem units_mul (a b : Dec) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    a.units * b.units = (if (a.neg != b.neg) = true then -((a.mant * b.mant : Nat) : Int) else (a.mant * b.mant : Nat)) * 10 ^ (56 - (a.scale + b.scale)) := by
  have he : (28 - a.scale) + (28 - b.scale) = 56 - (a.scale + b.scale) := by omega
  have key : ((a.mant * 10 ^ (28 - a.scale) : Nat) : Int) * ((b.mant * 10 ^ (28 - b.scale) : Nat) : Int)
      = ((a.mant * b.mant : Nat) : Int) * 10 ^ (56 - (a.scale + b.scale)) := by
    have : a.mant * 10 ^ (28 - a.scale) * (b.mant * 10 ^ (28 - b.scale)) = a.mant * b.mant * 10 ^ (56 - (a.scale + b.scale)) := by
      rw [← he, Nat.pow_add]; ac_rfl
    exact_mod_cast this
  unfold units
  cases a.neg <;> cases b.neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, bne_self_eq_false, Bool.bne_false, Bool.false_bne, Bool.bne_true, Bool.not_false, Bool.not_true] <;> grind

theorem mul_fit_exact (a b : Dec) (j : Nat) (hj : j ≤ 28) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28)
    (hdiv : (10 : Int) ^ (56 - j) ∣ a.units * b.units)
    (hlo : -(2 ^ 96 * 10 ^ (56 - j)) < a.units * b.units) (hhi : a.units * b.units < 2 ^ 96 * 10 ^ (56 - j)) :
    ∃ d, fit (a.neg != b.neg) (a.mant * b.mant) (a.scale + b.scale) = .ok d ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 ∧ d.units * 10 ^ 28 = a.units * b.units := by
  have hu := units_mul a b ha hb
  generalize hs : a.scale + b.scale = s at *
  generalize hng : (a.neg != b.neg) = ng at *
  generalize a.mant * b.mant = n at *
  generalize a.units * b.units = U at *
  have hs56 : s ≤ 56 := by omega
  have hP : (0 : Int) < 10 ^ (56 - s) := Int.pow_pos (by decide)
  generalize hc : (if ng = true then -(n : Int) else n) = c at hu
  have hcn : c.natAbs = n := by subst hc; cases ng <;> simp
  obtain ⟨t, ht, hdivt, hfitt, hst⟩ : ∃ t, t ≤ s ∧ 10 ^ t ∣ n ∧ n / 10 ^ t < 2 ^ 96 ∧ s - t ≤ 28 := by
    by_cases hjs : j ≤ s
    · refine ⟨s - j, by omega, ?_, ?_, by omega⟩
      · have h56 : (10 : Int) ^ (56 - j) = 10 ^ (s - j) * 10 ^ (56 - s) := by rw [← Int.pow_add]; congr 1; omega
        rw [hu, h56] at hdiv
        have := Int.dvd_of_mul_dvd_mul_right (Int.ne_of_gt hP) hdiv
        rw [← hcn]; exact Int.natAbs_dvd_natAbs.mpr (by simpa using this)
      · have h56 : (2 : Int) ^ 96 * 10 ^ (56 - j) = 2 ^ 96 * 10 ^ (s - j) * 10 ^ (56 - s) := by
          rw [Int.mul_assoc, ← Int.pow_add]; congr 2; omega
        rw [h56, hu] at hhi hlo
        have h1 : c < 2 ^ 96 * 10 ^ (s - j) := Int.lt_of_mul_lt_mul_right hhi (Int.le_of_lt hP)
        have h2 : -(2 ^ 96 * 10 ^ (s - j)) < c := by
          have : (-(2 ^ 96 * 10 ^ (s - j))) * 10 ^ (56 - s) < c * 10 ^ (56 - s) := by rw [Int.neg_mul]; exact hlo
          exact Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hP)
        have hcast : ((10 ^ (s - j) : Nat) : Int) = (10 : Int) ^ (s - j) := by push_cast; rfl
        have : n < 2 ^ 96 * 10 ^ (s - j) := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    · refine ⟨0, by omega, by simp, ?_, by omega⟩
      have hle : (10 : Int) ^ (56 - j) ≤ 10 ^ (56 - s) := by
        have := Nat.pow_le_pow_right (n := 10) (by omega) (show 56 - j ≤ 56 - s by omega)
        exact_mod_cast this
      have hhi' : c * 10 ^ (56 - s) < 2 ^ 96 * 10 ^ (56 - s) := by
        rw [← hu]; exact Int.lt_of_lt_of_le hhi (Int.mul_le_mul_of_nonneg_left hle (by decide))
      have hlo' : -(2 ^ 96) * 10 ^ (56 - s) < c * 10 ^ (56 - s) := by
        rw [← hu, Int.neg_mul]; exact Int.lt_of_le_of_lt (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left hle (by decide))) hlo
      have h1 := Int.lt_of_mul_lt_mul_right hhi' (Int.le_of_lt hP)
      have h2 := Int.lt_of_mul_lt_mul_right hlo' (Int.le_of_lt hP)
      simp; omega
  obtain ⟨d, hd, hd1, hd2, hd3⟩ := fit_exact ng n s t ht hdivt hfitt hst
  refine ⟨d, hd, hd1, hd2, ?_⟩
  rw [hc] at hd3
  -- d.units * 10^s = c * 10^28 and U = c * 10^(56-s)  ⇒  d.units * 10^28 = U
  rw [hu]
  have h56 : (10 : Int) ^ 56 = 10 ^ s * 10 ^ (56 - s) := by rw [← Int.pow_add]; congr 1; omega
  have hpos : (0 : Int) < 10 ^ s := Int.pow_pos (by decide)
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos)
  calc d.units * 10 ^ 28 * 10 ^ s = d.units * 10 ^ s * 10 ^ 28 := by ac_rfl
    _ = c * 10 ^ 28 * 10 ^ 28 := by rw [hd3]
    _ = c * 10 ^ (56 - s) * 10 ^ s := by rw [Int.mul_assoc, Int.mul_assoc, ← Int.pow_add, ← Int.pow_add]; congr 2; omega

theorem rhe_exact (p D : Nat) (hD : 0 < D) (h : D ∣ p) : rhe p D = p / D := by
  unfold rhe; have : p % D = 0 := Nat.mod_eq_zero_of_dvd h; simp [this]; omega

theorem units_mk_mul (ng : Bool) (p sp : Nat) (h : sp ≤ 28) :
    (Dec.mk ng p sp).units * 10 ^ 28 = (if ng = true then -((p : Nat) : Int) else (p : Int)) * 10 ^ (56 - sp) := by
  have he : (10 : Int) ^ (56 - sp) = 10 ^ (28 - sp) * 10 ^ 28 := by rw [← Int.pow_add]; congr 1; omega
  unfold units; rw [he]; cases ng <;> simp [Int.mul_assoc, Int.neg_mul]

theorem mul_exact (a b : Dec) (j : Nat) (hj : j ≤ 28) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28)
    (hdiv : (10 : Int) ^ (56 - j) ∣ a.units * b.units)
    (hlo : -(2 ^ 96 * 10 ^ (56 - j)) < a.units * b.units) (hhi : a.units * b.units < 2 ^ 96 * 10 ^ (56 - j)) :
    ∃ d, Dec.mul a b = .ok d ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 ∧ d.units * 10 ^ 28 = a.units * b.units := by
  have hu := units_mul a b ha hb
  -- divisibility of the raw product p by 10^(sp - j), when sp ≥ j
  have hpdiv : j ≤ a.scale + b.scale → 10 ^ (a.scale + b.scale - j) ∣ a.mant * b.mant := by
    intro hjs
    have h56 : (10 : Int) ^ (56 - j) = 10 ^ (a.scale + b.scale - j) * 10 ^ (56 - (a.scale + b.scale)) := by
      rw [← Int.pow_add]; congr 1; omega
    rw [hu, h56] at hdiv
    have := Int.dvd_of_mul_dvd_mul_right (Int.ne_of_gt (Int.pow_pos (by decide))) hdiv
    have := Int.natAbs_dvd_natAbs.mpr this
    split at this <;> simpa [Int.natAbs_mul] using this
  unfold Dec.mul
  dsimp only
  by_cases hsmall : a.mant < 2 ^ 32 ∧ b.mant < 2 ^ 32
  · rw [if_pos hsmall]
    have hp64 : a.mant * b.mant < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_lt_of_lt hsmall.1 hsmall.2; simpa using this
    by_cases h28 : a.scale + b.scale ≤ 28
    · rw [if_pos h28]
      refine ⟨_, rfl, by simpa using h28, by simp; omega, ?_⟩
      rw [units_mk_mul _ _ _ h28, hu]
    · rw [if_neg h28]
      by_cases h47 : a.scale + b.scale > 47
      · rw [if_pos h47]
        refine ⟨_, rfl, by simp, by simp, ?_⟩
        have hd := hpdiv (by omega)
        have hbig : 2 ^ 64 ≤ 10 ^ (a.scale + b.scale - j) := by
          have : 10 ^ 20 ≤ 10 ^ (a.scale + b.scale - j) := Nat.pow_le_pow_right (by omega) (by omega)
          have : (2 : Nat) ^ 64 ≤ 10 ^ 20 := by decide
          omega
        have hp0 : a.mant * b.mant = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        rw [hu, hp0]; simp [units]
      · rw [if_neg h47]
        have hd := hpdiv (by omega)
        have hD : 10 ^ (a.scale + b.scale - 28) ∣ a.mant * b.mant :=
          Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega)) hd
        rw [rhe_exact _ _ (Nat.pow_pos (by omega)) hD]
        refine ⟨_, rfl, by simp, ?_, ?_⟩
        · simp only; have := Nat.div_le_self (a.mant * b.mant) (10 ^ (a.scale + b.scale - 28)); omega
        · rw [units_mk_mul _ _ _ (Nat.le_refl _), hu]
          have hmul := Nat.div_mul_cancel hD
          have he : a.scale + b.scale - 28 + (56 - (a.scale + b.scale)) = 28 := by omega
          generalize hq : a.mant * b.mant / 10 ^ (a.scale + b.scale - 28) = q at *
          generalize hP : a.mant * b.mant = P at *
          rw [← hmul]
          have : ((q * 10 ^ (a.scale + b.scale - 28) : Nat) : Int) * 10 ^ (56 - (a.scale + b.scale)) = (q : Int) * 10 ^ (56 - 28) := by
            push_cast; rw [Int.mul_assoc, ← Int.pow_add, he]; rfl
          cases (a.neg != b.neg) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
  · rw [if_neg hsmall]
    by_cases hp0 : a.mant * b.mant = 0
    · rw [if_pos hp0]
      refine ⟨_, rfl, by simp, by simp, ?_⟩
      rw [hu, hp0]; simp [units]
    · rw [if_neg hp0]
      by_cases hfit : a.mant * b.mant < 2 ^ 96 ∧ a.scale + b.scale ≤ 28
      · rw [if_pos hfit]
        refine ⟨_, rfl, by simpa using hfit.2, by simpa using hfit.1, ?_⟩
        rw [units_mk_mul _ _ _ hfit.2, hu]
      · rw [if_neg hfit]
        exact mul_fit_exact a b j hj ha hb hdiv hlo hhi

theorem fit_go_valid (neg : Bool) (n s k fuel : Nat) (d : Dec) (h : fit.go neg n s k fuel = .ok d) :
    d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  induction fuel generalizing k with
  | zero => simp [fit.go] at h
  | succ fuel ih =>
    unfold fit.go at h
    split at h
    · dsimp only at h
      split at h
      · rename_i hc; cases h; exact ⟨by simp; omega, by simpa [mantLimit] using hc.2⟩
      · exact ih _ h
    · cases h

theorem fit_valid (neg : Bool) (n s : Nat) (d : Dec) (h : fit neg n s = .ok d) : d.scale ≤ 28 ∧ d.mant < 2 ^ 96 :=
  fit_go_valid neg n s 0 (s + 30) d h

theorem add_valid (a b d : Dec) (h : Dec.add a b = .ok d) (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96)
    (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96) : d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  unfold Dec.add at h
  split at h
  · exact fit_valid _ _ _ _ h
  · by_cases hlt : a.scale < b.scale
    · simp only [hlt, ↓reduceIte] at h
      split at h
      · cases h; exact hb
      · exact fit_valid _ _ _ _ h
    · simp only [hlt, ↓reduceIte] at h
      split at h
      · cases h; exact ha
      · exact fit_valid _ _ _ _ h

theorem mul_valid (a b d : Dec) (h : Dec.mul a b = .ok d) : d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  unfold Dec.mul at h
  dsimp only at h
  split at h
  · rename_i hsmall
    have hp64 : a.mant * b.mant < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_lt_of_lt hsmall.1 hsmall.2; simpa using this
    split at h
    · cases h; simp; omega
    · split at h
      · cases h; simp
      · cases h
        have := Nat.div_le_self (a.mant * b.mant) (10 ^ (a.scale + b.scale - 28))
        have : rhe (a.mant * b.mant) (10 ^ (a.scale + b.scale - 28)) ≤ a.mant * b.mant / 10 ^ (a.scale + b.scale - 28) + 1 := by
          unfold rhe; dsimp only; split <;> omega
        simp; omega
  · split at h
    · cases h; simp
    · split at h
      · rename_i hf; cases h; simp; omega
      · exact fit_valid _ _ _ _ h

theorem units_dvd_of_scale_le (d : Dec) (n : Nat) (h : d.scale ≤ n) (hn : n ≤ 28) :
    (10 : Int) ^ (28 - n) ∣ d.units := by
  have he : 28 - d.scale = (n - d.scale) + (28 - n) := by omega
  unfold units
  have : (10 : Int) ^ (28 - n) ∣ ((d.mant * 10 ^ (28 - d.scale) : Nat) : Int) := by
    rw [he, Nat.pow_add, ← Nat.mul_assoc]; push_cast; exact Int.dvd_mul_left _ _
  cases d.neg <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact this
  · exact Int.dvd_neg.mpr this

theorem round_of_scale_le (d : Dec) (n : Nat) (m : Rounding) (h : d.scale ≤ n) : round d n m = d := by
  unfold round roundTo; simp [h]

theorem round_scale (d : Dec) (n : Nat) (m : Rounding) : (round d n m).scale ≤ n := by
  unfold round roundTo; split <;> simp_all

theorem round_round (d : Dec) (n : Nat) (m m' : Rounding) : round (round d n m) n m' = round d n m :=
  round_of_scale_le _ _ _ (round_scale d n m)

theorem round_valid (d : Dec) (n : Nat) (m : Rounding) (hd : d.scale ≤ 28 ∧ d.mant < 2 ^ 96) (hn : n ≤ 28) :
    (round d n m).scale ≤ 28 ∧ (round d n m).mant < 2 ^ 96 := by
  unfold round roundTo
  split
  · exact hd
  · rename_i h
    refine ⟨by simp; omega, ?_⟩
    simp only
    have hb := (divPow10Round_bounds m d.neg d.mant (d.scale - n))
    have hk : 10 ≤ 10 ^ (d.scale - n) := by
      have := Nat.pow_le_pow_right (n := 10) (by omega) (show 1 ≤ d.scale - n by omega); simpa using this
    have hq : d.mant / 10 ^ (d.scale - n) * 10 ≤ d.mant := by
      have := Nat.div_mul_le_self d.mant (10 ^ (d.scale - n))
      have := Nat.mul_le_mul_left (d.mant / 10 ^ (d.scale - n)) hk
      omega
    -- rounding up adds at most one, and the quotient is at most a tenth of the mantissa
    by_cases h0 : d.mant = 0
    · simp [h0, divPow10Round]
    · omega

/-- Rounding a value that already has at most `n` decimals does not change it (it may change scale). -/
theorem round_units_of_dvd (d : Dec) (n : Nat) (m : Rounding) (hn : n ≤ 28) (hd : d.scale ≤ 28)
    (h : (10 : Int) ^ (28 - n) ∣ d.units) : (round d n m).units = d.units := by
  unfold round roundTo
  split
  · rfl
  · rename_i hlt
    have he : 28 - n = (d.scale - n) + (28 - d.scale) := by omega
    have hdiv : 10 ^ (d.scale - n) ∣ d.mant := by
      have h' : (10 : Int) ^ (28 - n) ∣ ((d.mant * 10 ^ (28 - d.scale) : Nat) : Int) := by
        unfold units at h; cases hneg : d.neg <;> simp [hneg] at h <;> first | exact h | exact Int.dvd_neg.mp h
      rw [he, Int.pow_add] at h'
      push_cast at h'
      have := Int.dvd_of_mul_dvd_mul_right (Int.ne_of_gt (Int.pow_pos (by decide))) h'
      exact_mod_cast this
    rw [divPow10Round_exact _ _ _ _ hdiv]
    unfold units
    simp only
    have : d.mant / 10 ^ (d.scale - n) * 10 ^ (28 - n) = d.mant * 10 ^ (28 - d.scale) := by
      rw [he, Nat.pow_add, ← Nat.mul_assoc, Nat.div_mul_cancel hdiv]
    rw [this]

/-! ## Forms for automation: keyed on the hypothesis `op a b = .ok d` / `.error e` that `split` produces. -/

@[simp] theorem units_lit_pos (m s : Nat) : (lit false m s).units = ((m * 10 ^ (28 - s) : Nat) : Int) := rfl
@[simp] theorem units_lit_neg (m s : Nat) : (lit true m s).units = -((m * 10 ^ (28 - s) : Nat) : Int) := rfl
@[simp] theorem lit_scale (neg : Bool) (m s : Nat) : (lit neg m s).scale = s := rfl
@[simp] theorem lit_mant (neg : Bool) (m s : Nat) : (lit neg m s).mant = m := rfl
@[simp] theorem negate_scale (d : Dec) : (negate d).scale = d.scale := rfl
@[simp] theorem negate_mant (d : Dec) : (negate d).mant = d.mant := rfl

/-- Per-mode forms of `round_units_near` (easier for `grind` to instantiate). -/
theorem round_even_near (d : Dec) (n : Nat) (hd : d.scale ≤ 28) (hn : n ≤ 28) :
    2 * (round d n .toEven).units ≤ 2 * d.units + 10 ^ (28 - n) ∧ 2 * d.units ≤ 2 * (round d n .toEven).units + 10 ^ (28 - n) :=
  round_units_near d n .toEven (.inl rfl) hd hn
theorem round_away_near (d : Dec) (n : Nat) (hd : d.scale ≤ 28) (hn : n ≤ 28) :
    2 * (round d n .awayFromZero).units ≤ 2 * d.units + 10 ^ (28 - n) ∧ 2 * d.units ≤ 2 * (round d n .awayFromZero).units + 10 ^ (28 - n) :=
  round_units_near d n .awayFromZero (.inr rfl) hd hn
theorem round_valid' (d : Dec) (n : Nat) (m : Rounding) (hs : d.scale ≤ 28) (hm : d.mant < 2 ^ 96) (hn : n ≤ 28) :
    (round d n m).scale ≤ 28 ∧ (round d n m).mant < 2 ^ 96 := round_valid d n m ⟨hs, hm⟩ hn
/-- The rounded value is a whole number of `10^-n` steps. -/
theorem round_dvd (d : Dec) (n : Nat) (m : Rounding) (hn : n ≤ 28) : (10 : Int) ^ (28 - n) ∣ (round d n m).units :=
  units_dvd_of_scale_le _ n (round_scale d n m) hn

theorem add_ok_units (a b d : Dec) (h : Dec.add a b = .ok d) (j : Nat) (hj : j ≤ 28)
    (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) (ham : a.mant < 2 ^ 96) (hbm : b.mant < 2 ^ 96) (hdiv : (10 : Int) ^ (28 - j) ∣ a.units + b.units)
    (hlo : -(2 ^ 96 * 10 ^ (28 - j)) < a.units + b.units) (hhi : a.units + b.units < 2 ^ 96 * 10 ^ (28 - j)) :
    d.units = a.units + b.units := by
  obtain ⟨d', h', -, -, hu⟩ := add_exact a b j hj ha hb ham hbm hdiv hlo hhi
  rw [h] at h'; cases h'; exact hu

theorem add_not_error (a b : Dec) (e : DecError) (h : Dec.add a b = .error e) (j : Nat) (hj : j ≤ 28)
    (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) (ham : a.mant < 2 ^ 96) (hbm : b.mant < 2 ^ 96) (hdiv : (10 : Int) ^ (28 - j) ∣ a.units + b.units)
    (hlo : -(2 ^ 96 * 10 ^ (28 - j)) < a.units + b.units) (hhi : a.units + b.units < 2 ^ 96 * 10 ^ (28 - j)) : False := by
  obtain ⟨d', h', -⟩ := add_exact a b j hj ha hb ham hbm hdiv hlo hhi
  rw [h] at h'; cases h'

theorem sub_ok_units (a b d : Dec) (h : Dec.sub a b = .ok d) (j : Nat) (hj : j ≤ 28)
    (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) (ham : a.mant < 2 ^ 96) (hbm : b.mant < 2 ^ 96) (hdiv : (10 : Int) ^ (28 - j) ∣ a.units - b.units)
    (hlo : -(2 ^ 96 * 10 ^ (28 - j)) < a.units - b.units) (hhi : a.units - b.units < 2 ^ 96 * 10 ^ (28 - j)) :
    d.units = a.units - b.units := by
  unfold Dec.sub at h
  have := add_ok_units a (negate b) d h j hj ha (by simpa using hb) ham (by simpa using hbm) (by rw [units_negate]; simpa [Int.sub_eq_add_neg] using hdiv)
    (by rw [units_negate]; omega) (by rw [units_negate]; omega)
  rw [this, units_negate]; omega

theorem sub_not_error (a b : Dec) (e : DecError) (h : Dec.sub a b = .error e) (j : Nat) (hj : j ≤ 28)
    (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) (ham : a.mant < 2 ^ 96) (hbm : b.mant < 2 ^ 96) (hdiv : (10 : Int) ^ (28 - j) ∣ a.units - b.units)
    (hlo : -(2 ^ 96 * 10 ^ (28 - j)) < a.units - b.units) (hhi : a.units - b.units < 2 ^ 96 * 10 ^ (28 - j)) : False := by
  unfold Dec.sub at h
  exact add_not_error a (negate b) e h j hj ha (by simpa using hb) ham (by simpa using hbm) (by rw [units_negate]; simpa [Int.sub_eq_add_neg] using hdiv)
    (by rw [units_negate]; omega) (by rw [units_negate]; omega)

theorem sub_valid (a b d : Dec) (h : Dec.sub a b = .ok d) (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96)
    (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96) : d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  unfold Dec.sub at h; exact add_valid _ _ _ h ha (by simpa using hb)

theorem mul_ok_units (a b d : Dec) (h : Dec.mul a b = .ok d) (j : Nat) (hj : j ≤ 28)
    (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) (hdiv : (10 : Int) ^ (56 - j) ∣ a.units * b.units)
    (hlo : -(2 ^ 96 * 10 ^ (56 - j)) < a.units * b.units) (hhi : a.units * b.units < 2 ^ 96 * 10 ^ (56 - j)) :
    d.units * 10 ^ 28 = a.units * b.units := by
  obtain ⟨d', h', -, -, hu⟩ := mul_exact a b j hj ha hb hdiv hlo hhi
  rw [h] at h'; cases h'; exact hu

theorem mul_not_error (a b : Dec) (e : DecError) (h : Dec.mul a b = .error e) (j : Nat) (hj : j ≤ 28)
    (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) (hdiv : (10 : Int) ^ (56 - j) ∣ a.units * b.units)
    (hlo : -(2 ^ 96 * 10 ^ (56 - j)) < a.units * b.units) (hhi : a.units * b.units < 2 ^ 96 * 10 ^ (56 - j)) : False := by
  obtain ⟨d', h', -⟩ := mul_exact a b j hj ha hb hdiv hlo hhi
  rw [h] at h'; cases h'

theorem units_max (a b : Dec) : (Dec.max a b).units = Max.max a.units b.units := by
  unfold Dec.max cmp; split <;> split <;> (try split) <;> simp_all <;> omega
theorem units_min (a b : Dec) : (Dec.min a b).units = Min.min a.units b.units := by
  unfold Dec.min cmp; split <;> split <;> (try split) <;> simp_all <;> omega
theorem max_valid (a b : Dec) : (Dec.max a b = a) ∨ (Dec.max a b = b) := by unfold Dec.max; split <;> simp
theorem min_valid (a b : Dec) : (Dec.min a b = a) ∨ (Dec.min a b = b) := by unfold Dec.min; split <;> simp


/-! ## Automation layer

`grind` handles big *coefficients* well but not divisibility by huge moduli, so "this value has at
most 2 decimals" is expressed as an equation `d.units = 10^26 * cents d` with `cents` opaque.
Lemmas below are keyed (via `grind_pattern`) on the terms the translator produces. -/

/-- The value in whole cents (meaningful when the value has at most 2 decimals). -/
@[irreducible] def cents (d : Dec) : Int := d.units / 100000000000000000000000000

theorem cents_spec (d : Dec) (h : (100000000000000000000000000 : Int) ∣ d.units) : d.units = 100000000000000000000000000 * cents d := by
  unfold cents; exact (Int.mul_ediv_cancel' h).symm

theorem dvd_of_cents (d : Dec) (c : Int) (h : d.units = 100000000000000000000000000 * c) : (100000000000000000000000000 : Int) ∣ d.units := ⟨c, h⟩

/-- Rounding to 2 decimals gives whole cents. -/
theorem round2_cents (d : Dec) (m : Rounding) : (round d 2 m).units = 100000000000000000000000000 * cents (round d 2 m) :=
  cents_spec _ (by simpa using round_dvd d 2 m (by decide))
grind_pattern round2_cents => round d 2 m

/-- `Math.Round(d, 2) == d` (the usual "is whole cents" check) means `d` is whole cents. -/
theorem cents_of_round2_eq (d : Dec) (m : Rounding) (h : (round d 2 m).units = d.units) :
    d.units = 100000000000000000000000000 * cents d := by
  apply cents_spec; rw [← h]; simpa using round_dvd d 2 m (by decide)
grind_pattern cents_of_round2_eq => round d 2 m

theorem round2_even_near (d : Dec) (hd : d.scale ≤ 28) :
    2 * (round d 2 .toEven).units ≤ 2 * d.units + 100000000000000000000000000 ∧ 2 * d.units ≤ 2 * (round d 2 .toEven).units + 100000000000000000000000000 := by
  simpa using round_even_near d 2 hd (by decide)
grind_pattern round2_even_near => round d 2 .toEven
theorem round2_away_near (d : Dec) (hd : d.scale ≤ 28) :
    2 * (round d 2 .awayFromZero).units ≤ 2 * d.units + 100000000000000000000000000 ∧ 2 * d.units ≤ 2 * (round d 2 .awayFromZero).units + 100000000000000000000000000 := by
  simpa using round_away_near d 2 hd (by decide)
grind_pattern round2_away_near => round d 2 .awayFromZero
grind_pattern round_valid' => round d n m
grind_pattern round_nonneg => round d n m

/-- Literals with at most 2 decimals are whole cents. -/
theorem lit_cents (neg : Bool) (m s : Nat) (h : s ≤ 2) : (lit neg m s).units = 100000000000000000000000000 * cents (lit neg m s) := by
  apply cents_spec
  have he : 28 - s = (2 - s) + 26 := by omega
  have hn : (10 ^ 26 : Nat) ∣ m * 10 ^ (28 - s) := by
    rw [he, Nat.pow_add]; exact ⟨m * 10 ^ (2 - s), by ac_rfl⟩
  have hK : (100000000000000000000000000 : Int) = ((10 ^ 26 : Nat) : Int) := by decide
  rw [hK]
  cases neg <;> simp only [units_lit_pos, units_lit_neg]
  · exact Int.natCast_dvd_natCast.mpr hn
  · exact Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hn)
grind_pattern lit_cents => lit neg m s
grind_pattern units_lit_pos => lit false m s
grind_pattern units_lit_neg => lit true m s
attribute [grind =] lit_scale lit_mant

theorem ofInt32_units (i : Int32) : (ofInt32 i).units = 10000000000000000000000000000 * i.toInt := by
  unfold ofInt32; rw [units_ofInt]; omega
grind_pattern ofInt32_units => ofInt32 i
@[grind =] theorem ofInt32_scale (i : Int32) : (ofInt32 i).scale = 0 := rfl
theorem ofInt32_mant (i : Int32) : (ofInt32 i).mant < 2 ^ 96 := by
  unfold ofInt32 ofInt; simp only
  have h1 : i.toInt < 2147483648 := by simpa using Int32.toInt_lt i
  have h2 : -2147483648 ≤ i.toInt := by simpa using Int32.le_toInt i
  have : i.toInt.natAbs < 2147483649 := by
    generalize i.toInt = x at *
    have hc : ((x.natAbs : Nat) : Int) < ((2147483649 : Nat) : Int) := by
      by_cases hx : 0 ≤ x
      · rw [Int.natAbs_of_nonneg hx]; omega
      · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; omega
    exact Int.ofNat_lt.mp hc
  show i.toInt.natAbs < 2 ^ 96
  exact Nat.lt_trans this (by decide)
grind_pattern ofInt32_mant => ofInt32 i

/-! Exactness: whole cents ± whole cents. -/

theorem add_cents (a b d : Dec) (h : Dec.add a b = .ok d)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96)
    (hca : a.units = 100000000000000000000000000 * cents a) (hcb : b.units = 100000000000000000000000000 * cents b)
    (hlo : -79228162514264337593543950336 < cents a + cents b) (hhi : cents a + cents b < 79228162514264337593543950336) :
    d.units = a.units + b.units ∧ d.units = 100000000000000000000000000 * cents d ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  have hu := add_ok_units a b d h 2 (by decide) ha.1 hb.1 ha.2 hb.2
    (by rw [hca, hcb]; exact ⟨cents a + cents b, by simp [Int.mul_add]⟩) (by rw [hca, hcb]; simp; omega) (by rw [hca, hcb]; simp; omega)
  exact ⟨hu, cents_spec d (by rw [hu, hca, hcb]; exact ⟨cents a + cents b, by simp [Int.mul_add]⟩), add_valid a b d h ha hb⟩
grind_pattern add_cents => Dec.add a b, Except.ok d

theorem add_cents_ne (a b : Dec) (e : DecError) (h : Dec.add a b = .error e)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96)
    (hca : a.units = 100000000000000000000000000 * cents a) (hcb : b.units = 100000000000000000000000000 * cents b)
    (hlo : -79228162514264337593543950336 < cents a + cents b) (hhi : cents a + cents b < 79228162514264337593543950336) : False :=
  add_not_error a b e h 2 (by decide) ha.1 hb.1 ha.2 hb.2
    (by rw [hca, hcb]; exact ⟨cents a + cents b, by simp [Int.mul_add]⟩) (by rw [hca, hcb]; simp; omega) (by rw [hca, hcb]; simp; omega)
grind_pattern add_cents_ne => Dec.add a b, Except.error e

/-- Exactness for small results (no divisibility needed), e.g. the difference of nearby values. -/
theorem add_small (a b d : Dec) (h : Dec.add a b = .ok d)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96)
    (hlo : -79228162514264337593543950336 < a.units + b.units) (hhi : a.units + b.units < 79228162514264337593543950336) :
    d.units = a.units + b.units ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 :=
  ⟨add_ok_units a b d h 28 (by decide) ha.1 hb.1 ha.2 hb.2 (by simp) (by simpa using hlo) (by simpa using hhi), add_valid a b d h ha hb⟩
grind_pattern add_small => Dec.add a b, Except.ok d

theorem add_small_ne (a b : Dec) (e : DecError) (h : Dec.add a b = .error e)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96)
    (hlo : -79228162514264337593543950336 < a.units + b.units) (hhi : a.units + b.units < 79228162514264337593543950336) : False :=
  add_not_error a b e h 28 (by decide) ha.1 hb.1 ha.2 hb.2 (by simp) (by simpa using hlo) (by simpa using hhi)
grind_pattern add_small_ne => Dec.add a b, Except.error e

theorem sub_cents (a b d : Dec) (h : Dec.sub a b = .ok d)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96)
    (hca : a.units = 100000000000000000000000000 * cents a) (hcb : b.units = 100000000000000000000000000 * cents b)
    (hlo : -79228162514264337593543950336 < cents a - cents b) (hhi : cents a - cents b < 79228162514264337593543950336) :
    d.units = a.units - b.units ∧ d.units = 100000000000000000000000000 * cents d ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  have hu := sub_ok_units a b d h 2 (by decide) ha.1 hb.1 ha.2 hb.2
    (by rw [hca, hcb]; exact ⟨cents a - cents b, by simp [Int.mul_sub]⟩) (by rw [hca, hcb]; simp; omega) (by rw [hca, hcb]; simp; omega)
  exact ⟨hu, cents_spec d (by rw [hu, hca, hcb]; exact ⟨cents a - cents b, by simp [Int.mul_sub]⟩), sub_valid a b d h ha hb⟩
grind_pattern sub_cents => Dec.sub a b, Except.ok d

theorem sub_cents_ne (a b : Dec) (e : DecError) (h : Dec.sub a b = .error e)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96)
    (hca : a.units = 100000000000000000000000000 * cents a) (hcb : b.units = 100000000000000000000000000 * cents b)
    (hlo : -79228162514264337593543950336 < cents a - cents b) (hhi : cents a - cents b < 79228162514264337593543950336) : False :=
  sub_not_error a b e h 2 (by decide) ha.1 hb.1 ha.2 hb.2
    (by rw [hca, hcb]; exact ⟨cents a - cents b, by simp [Int.mul_sub]⟩) (by rw [hca, hcb]; simp; omega) (by rw [hca, hcb]; simp; omega)
grind_pattern sub_cents_ne => Dec.sub a b, Except.error e

/-- Exactness for small results (no divisibility needed), e.g. the difference of nearby values. -/
theorem sub_small (a b d : Dec) (h : Dec.sub a b = .ok d)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96)
    (hlo : -79228162514264337593543950336 < a.units - b.units) (hhi : a.units - b.units < 79228162514264337593543950336) :
    d.units = a.units - b.units ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 :=
  ⟨sub_ok_units a b d h 28 (by decide) ha.1 hb.1 ha.2 hb.2 (by simp) (by simpa using hlo) (by simpa using hhi), sub_valid a b d h ha hb⟩
grind_pattern sub_small => Dec.sub a b, Except.ok d

theorem sub_small_ne (a b : Dec) (e : DecError) (h : Dec.sub a b = .error e)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28 ∧ b.mant < 2 ^ 96)
    (hlo : -79228162514264337593543950336 < a.units - b.units) (hhi : a.units - b.units < 79228162514264337593543950336) : False :=
  sub_not_error a b e h 28 (by decide) ha.1 hb.1 ha.2 hb.2 (by simp) (by simpa using hlo) (by simpa using hhi)
grind_pattern sub_small_ne => Dec.sub a b, Except.error e

/-! Exactness: whole cents × whole cents is exact at 4 decimals (e.g. an amount times a rate like 1.20). -/
theorem mul_cents (a b d : Dec) (h : Dec.mul a b = .ok d)
    (ha : a.scale ≤ 28) (hb : b.scale ≤ 28)
    (hca : a.units = 100000000000000000000000000 * cents a) (hcb : b.units = 100000000000000000000000000 * cents b)
    (hlo : -79228162514264337593543950336 < cents a * cents b) (hhi : cents a * cents b < 79228162514264337593543950336) :
    d.units = 1000000000000000000000000 * (cents a * cents b) ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  have hprod : a.units * b.units = 10 ^ (56 - 4) * (cents a * cents b) := by
    rw [hca, hcb]; simp only [Nat.reduceSub]; rw [show (10 : Int) ^ 52 = 100000000000000000000000000 * 100000000000000000000000000 by decide]; ac_rfl
  have hu := mul_ok_units a b d h 4 (by decide) ha hb
    (by rw [hprod]; exact ⟨_, rfl⟩) (by rw [hprod]; simp; omega) (by rw [hprod]; simp; omega)
  refine ⟨?_, mul_valid a b d h⟩
  rw [hprod] at hu
  simp only [Nat.reduceSub] at hu
  have h52 : (10 : Int) ^ 52 = 10000000000000000000000000000 * 1000000000000000000000000 := by decide
  have h28 : (10 : Int) ^ 28 = 10000000000000000000000000000 := by decide
  rw [h52, h28] at hu
  generalize cents a * cents b = X at *
  omega
grind_pattern mul_cents => Dec.mul a b, Except.ok d

theorem mul_cents_ne (a b : Dec) (e : DecError) (h : Dec.mul a b = .error e)
    (ha : a.scale ≤ 28) (hb : b.scale ≤ 28)
    (hca : a.units = 100000000000000000000000000 * cents a) (hcb : b.units = 100000000000000000000000000 * cents b)
    (hlo : -79228162514264337593543950336 < cents a * cents b) (hhi : cents a * cents b < 79228162514264337593543950336) : False := by
  have hprod : a.units * b.units = 10 ^ (56 - 4) * (cents a * cents b) := by
    rw [hca, hcb]; simp only [Nat.reduceSub]; rw [show (10 : Int) ^ 52 = 100000000000000000000000000 * 100000000000000000000000000 by decide]; ac_rfl
  exact mul_not_error a b e h 4 (by decide) ha hb
    (by rw [hprod]; exact ⟨_, rfl⟩) (by rw [hprod]; simp; omega) (by rw [hprod]; simp; omega)
grind_pattern mul_cents_ne => Dec.mul a b, Except.error e

grind_pattern add_valid => Dec.add a b, Except.ok d
grind_pattern sub_valid => Dec.sub a b, Except.ok d
grind_pattern mul_valid => Dec.mul a b, Except.ok d

/-! ## Division -/

theorem rhe_le_of_le_mul (n d c : Nat) (hd : 0 < d) (h : n ≤ c * d) : rhe n d ≤ c := by
  unfold rhe; dsimp only
  have hq : n / d ≤ c := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact h)
  have hdm := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n hd
  split
  · rename_i hup
    -- rounding up needs a nonzero remainder, so the quotient is strictly below c
    have hr : n % d ≠ 0 := by intro h0; rw [h0] at hup; omega
    have : n / d < c := by
      rcases Nat.lt_or_ge (n / d) c with h' | h'
      · exact h'
      · exfalso
        have h1 : d * c ≤ d * (n / d) := Nat.mul_le_mul_left d h'
        rw [Nat.mul_comm c d] at h
        omega
    omega
  · exact hq

theorem rhe_le_succ (n d : Nat) : rhe n d ≤ n / d + 1 := by
  unfold rhe; dsimp only; split <;> omega

theorem fitND_go_ok (num den s fuel : Nat) (hfuel : s < fuel) (h0 : rhe num den < mantLimit) :
    ∃ m s', fitND.go num den s fuel = .ok (m, s') ∧ s' ≤ s ∧ m = rhe (num * 10 ^ s') den ∧ m < mantLimit := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    unfold fitND.go; dsimp only
    by_cases hf : rhe (num * 10 ^ s) den < mantLimit
    · rw [if_pos hf]; exact ⟨_, _, rfl, Nat.le_refl _, rfl, hf⟩
    · rw [if_neg hf]
      by_cases hs : s = 0
      · subst hs; simp at hf; exact absurd h0 (by simpa using hf)
      · rw [if_neg hs]
        obtain ⟨m, s', h1, h2, h3, h4⟩ := ih (s - 1) (by omega)
        exact ⟨m, s', h1, by omega, h3, h4⟩

theorem fitND_ok (num den sMax : Nat) (h0 : rhe num den < mantLimit) :
    ∃ m s', fitND num den sMax = .ok (m, s') ∧ s' ≤ sMax ∧ m = rhe (num * 10 ^ s') den ∧ m < mantLimit :=
  fitND_go_ok num den sMax (sMax + 1) (by omega) h0

theorem fitND_go_spec (num den s fuel m s' : Nat) (h : fitND.go num den s fuel = .ok (m, s')) :
    s' ≤ s ∧ m = rhe (num * 10 ^ s') den ∧ m < mantLimit := by
  induction fuel generalizing s with
  | zero => simp [fitND.go] at h
  | succ fuel ih =>
    unfold fitND.go at h; dsimp only at h
    split at h
    · rename_i hf; cases h; exact ⟨Nat.le_refl _, rfl, hf⟩
    · split at h
      · cases h
      · obtain ⟨h1, h2, h3⟩ := ih _ h; exact ⟨by omega, h2, h3⟩

theorem stripZeros_spec (m s fuel : Nat) (hs : s ≤ 28) :
    (stripZeros m s fuel).2 ≤ s ∧
    (stripZeros m s fuel).1 * 10 ^ (28 - (stripZeros m s fuel).2) = m * 10 ^ (28 - s) ∧
    (stripZeros m s fuel).1 ≤ m := by
  induction fuel generalizing m s with
  | zero => simp [stripZeros]
  | succ fuel ih =>
    unfold stripZeros
    split
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := ih (m / 10) (s - 1) (by omega)
      refine ⟨by omega, ?_, by have := Nat.div_le_self m 10; omega⟩
      rw [h2]
      have hm : m / 10 * 10 = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc.2)
      have he : 28 - (s - 1) = (28 - s) + 1 := by omega
      rw [he, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, hm]
    · exact ⟨Nat.le_refl _, rfl, Nat.le_refl _⟩

/-- Dividing a valid decimal by one of magnitude ≥ 1 never throws. -/
theorem div_ne_error (a b : Dec) (e : DecError) (h : Dec.div a b = .error e)
    (ha : a.mant < 2 ^ 96) (hb1 : 10 ^ b.scale ≤ b.mant) : False := by
  have ha' : a.mant < mantLimit := ha
  have hbpos : 0 < b.mant := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hb1
  unfold Dec.div at h
  rw [if_neg (by omega)] at h
  split at h
  · rename_i hex
    split at h
    · cases h
    · rename_i hlt
      rw [if_pos] at h; · cases h
      -- v = (a.mant / b.mant) * 10^(sb - sa) ≤ a.mant
      have hle : a.mant / b.mant * 10 ^ (b.scale - a.scale) ≤ a.mant := by
        have h1 : 10 ^ (b.scale - a.scale) ≤ b.mant :=
          Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hb1
        calc a.mant / b.mant * 10 ^ (b.scale - a.scale) ≤ a.mant / b.mant * b.mant := Nat.mul_le_mul_left _ h1
          _ ≤ a.mant := Nat.div_mul_le_self _ _
      omega
  · split at h
    · rename_i e' heq
      have hden : 0 < b.mant * 10 ^ a.scale := Nat.mul_pos hbpos (Nat.pow_pos (by omega))
      obtain ⟨m, s', hok, -⟩ := fitND_ok (a.mant * 10 ^ b.scale) (b.mant * 10 ^ a.scale) 28 (by
        have := rhe_le_of_le_mul (a.mant * 10 ^ b.scale) (b.mant * 10 ^ a.scale) a.mant hden (by
          calc a.mant * 10 ^ b.scale ≤ a.mant * b.mant := Nat.mul_le_mul_left _ hb1
            _ ≤ a.mant * (b.mant * 10 ^ a.scale) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
            _ = a.mant * (b.mant * 10 ^ a.scale) := rfl)
        omega)
      rw [hok] at heq; cases heq
    · cases h

theorem div_mag (a b d : Dec) (h : Dec.div a b = .ok d) (ha : a.scale ≤ 28) (ham : a.mant < 2 ^ 96)
    (hb1 : 10 ^ b.scale ≤ b.mant) :
    d.mant * 10 ^ (28 - d.scale) ≤ a.mant * 10 ^ (28 - a.scale) + 10 ^ 28 ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  have ham' : a.mant < mantLimit := by unfold mantLimit; exact ham
  have hbpos : 0 < b.mant := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hb1
  -- q * 10^sb ≤ a.mant  whenever q = a.mant / b.mant
  have hq : a.mant / b.mant * 10 ^ b.scale ≤ a.mant :=
    Nat.le_trans (Nat.mul_le_mul_left _ hb1) (Nat.div_mul_le_self _ _)
  unfold Dec.div at h
  rw [if_neg (by omega)] at h
  split at h
  · split at h
    · rename_i hge
      cases h
      refine ⟨?_, by simp; omega, by simp; have := Nat.div_le_self a.mant b.mant; unfold mantLimit at ham'; omega⟩
      simp only
      have he : 28 - (a.scale - b.scale) = b.scale + (28 - a.scale) := by omega
      rw [he, Nat.pow_add, ← Nat.mul_assoc]
      have := Nat.mul_le_mul_right (10 ^ (28 - a.scale)) hq
      omega
    · rename_i hlt
      by_cases hv : a.mant / b.mant * 10 ^ (b.scale - a.scale) < mantLimit
      · simp only [hv, ↓reduceIte] at h
        cases h
        refine ⟨?_, by simp, by simp; unfold mantLimit at hv; exact hv⟩
        simp only
        have he : b.scale - a.scale + 28 = b.scale + (28 - a.scale) := by omega
        rw [Nat.mul_assoc, ← Nat.pow_add, he, Nat.pow_add, ← Nat.mul_assoc]
        have := Nat.mul_le_mul_right (10 ^ (28 - a.scale)) hq
        omega
      · simp only [hv, ↓reduceIte] at h
        cases h
  · split at h
    · cases h
    · rename_i m s heq
      generalize hsz : stripZeros m s 29 = sz at h
      obtain ⟨m', s'⟩ := sz
      simp only at h
      cases h
      have hsz' := stripZeros_spec m s 29
      rw [hsz] at hsz'
      have hden : 0 < b.mant * 10 ^ a.scale := Nat.mul_pos hbpos (Nat.pow_pos (by omega))
      obtain ⟨hs, hm, hlim⟩ := fitND_go_spec _ _ _ _ _ _ heq
      obtain ⟨h1, h2, h3⟩ := hsz' hs
      refine ⟨?_, by simp; omega, by simp; unfold mantLimit at hlim; omega⟩
      simp only
      rw [h2, hm]
      -- rhe(n, den) * 10^(28-s) ≤ n*10^(28-s)/den + 10^(28-s) ≤ num*10^28/den + 10^28 ≤ |a| + 10^28
      generalize hN : a.mant * 10 ^ b.scale = num at *
      generalize hD : b.mant * 10 ^ a.scale = den at *
      have hr := rhe_le_succ (num * 10 ^ s) den
      have hpow : 10 ^ (28 - s) ≤ 10 ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
      have hk : (num * 10 ^ s / den) * 10 ^ (28 - s) ≤ num * 10 ^ s * 10 ^ (28 - s) / den := by
        have := Nat.mul_div_le_mul_div_assoc (10 ^ (28 - s)) (num * 10 ^ s) den
        rw [Nat.mul_comm (10 ^ (28 - s)) (num * 10 ^ s)] at this
        rw [Nat.mul_comm (num * 10 ^ s / den)]; exact this
      have hs28 : num * 10 ^ s * 10 ^ (28 - s) = num * 10 ^ 28 := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      have hmain : num * 10 ^ 28 / den ≤ a.mant * 10 ^ (28 - a.scale) := by
        apply Nat.div_le_of_le_mul
        rw [← hN, ← hD]
        have e1 : a.mant * 10 ^ b.scale * 10 ^ 28 = (10 ^ b.scale) * (a.mant * 10 ^ 28) := by ac_rfl
        have e2 : b.mant * 10 ^ a.scale * (a.mant * 10 ^ (28 - a.scale)) = b.mant * (a.mant * (10 ^ a.scale * 10 ^ (28 - a.scale))) := by ac_rfl
        rw [e1, e2, ← Nat.pow_add, show a.scale + (28 - a.scale) = 28 by omega]
        exact Nat.mul_le_mul_right _ hb1
      have := Nat.mul_le_mul_right (10 ^ (28 - s)) hr
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [hs28] at hk
      omega

theorem units_abs (d : Dec) : Max.max d.units (-d.units) = ((d.mant * 10 ^ (28 - d.scale) : Nat) : Int) := by
  have := Int.natCast_nonneg (d.mant * 10 ^ (28 - d.scale))
  unfold units
  generalize ((d.mant * 10 ^ (28 - d.scale) : Nat) : Int) = x at *
  cases d.neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem mant_ge_of_abs_ge_one (b : Dec) (hb : b.scale ≤ 28)
    (h : 10000000000000000000000000000 ≤ b.units ∨ b.units ≤ -10000000000000000000000000000) : 10 ^ b.scale ≤ b.mant := by
  have ha := units_abs b
  have h1 : (10000000000000000000000000000 : Int) ≤ ((b.mant * 10 ^ (28 - b.scale) : Nat) : Int) := by
    rw [← ha]; rcases h with h | h <;> omega
  have h2 : 10 ^ 28 ≤ b.mant * 10 ^ (28 - b.scale) := by
    have : (10000000000000000000000000000 : Int) = ((10 ^ 28 : Nat) : Int) := by decide
    rw [this] at h1; exact_mod_cast h1
  have h3 : 10 ^ b.scale * 10 ^ (28 - b.scale) ≤ b.mant * 10 ^ (28 - b.scale) := by
    rw [← Nat.pow_add, show b.scale + (28 - b.scale) = 28 by omega]; exact h2
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by omega))

/-- `a / b` with `|b| ≥ 1`: never more than `|a| + 1` in magnitude, and a valid decimal. -/
theorem div_ok (a b d : Dec) (h : Dec.div a b = .ok d)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28)
    (hb1 : 10000000000000000000000000000 ≤ b.units ∨ b.units ≤ -10000000000000000000000000000) :
    d.units ≤ Max.max a.units (-a.units) + 10000000000000000000000000000 ∧
    -(Max.max a.units (-a.units)) - 10000000000000000000000000000 ≤ d.units ∧ d.scale ≤ 28 ∧ d.mant < 2 ^ 96 := by
  obtain ⟨h1, h2, h3⟩ := div_mag a b d h ha.1 ha.2 (mant_ge_of_abs_ge_one b hb hb1)
  have hd := units_abs d
  have haa := units_abs a
  have hc : ((d.mant * 10 ^ (28 - d.scale) : Nat) : Int) ≤ ((a.mant * 10 ^ (28 - a.scale) : Nat) : Int) + 10000000000000000000000000000 := by
    have : (10000000000000000000000000000 : Int) = ((10 ^ 28 : Nat) : Int) := by decide
    rw [this]; exact_mod_cast h1
  refine ⟨by omega, by omega, h2, h3⟩

theorem div_ne (a b : Dec) (e : DecError) (h : Dec.div a b = .error e)
    (ha : a.scale ≤ 28 ∧ a.mant < 2 ^ 96) (hb : b.scale ≤ 28)
    (hb1 : 10000000000000000000000000000 ≤ b.units ∨ b.units ≤ -10000000000000000000000000000) : False :=
  div_ne_error a b e h ha.2 (mant_ge_of_abs_ge_one b hb hb1)

/-- Division by zero raises DivideByZeroException, never OverflowException. -/
theorem div_overflow_nonzero (a b : Dec) (h : Dec.div a b = .error .overflow) : b.units ≠ 0 := by
  intro hu
  have hm : b.mant = 0 := by
    have := units_abs b; rw [hu] at this; simp at this
    rcases Nat.mul_eq_zero.mp (by exact_mod_cast this.symm) with h0 | h0
    · exact h0
    · exact absurd h0 (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by omega)))
  unfold Dec.div at h; rw [if_pos hm] at h; cases h
grind_pattern div_overflow_nonzero => Dec.div a b, Except.error DecError.overflow

grind_pattern div_ok => Dec.div a b, Except.ok d
grind_pattern div_ne => Dec.div a b, Except.error e

#print axioms div_ok
#print axioms add_exact
#print axioms mul_exact
#print axioms round_units_near

end LeanVerify.Dec
