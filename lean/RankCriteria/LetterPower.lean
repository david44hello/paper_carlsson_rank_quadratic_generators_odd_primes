-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupTable

@[expose] public section
noncomputable section

namespace RankCriteria.LetterPower

open Module

open CupData Weight
variable {k V : Type*} [Field k] [Ring V] [Algebra k V] {m n : ℕ}

theorem expansion (v : Monomial m n → V) (hv : v (∅, 0) = 1)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 →
      v x * v y = ((-1 : k)^CupTable.crossings x.1 y.1) • v (joinWord x y))
    (i : Fin n) (d : ℕ) : v (pureEven m i d) = v (pureEven m i 1) ^ d := by
  induction d with
  | zero =>
    have h0 : pureEven m i 0 = (∅, 0) := by
      apply Prod.ext
      · rfl
      · funext j
        by_cases h : j = i
        · subst j
          simp [pureEven]
        · simp [pureEven, Pi.single_eq_of_ne h]
    rw [h0, hv, pow_zero]
  | succ d ih =>
    have hjoin : joinWord (pureEven m i d) (pureEven m i 1) =
        pureEven m i (d + 1) := by
      apply Prod.ext
      · simp [joinWord, pureEven]
      · funext j
        by_cases h : j = i
        · subst j
          simp [joinWord, pureEven]
        · simp [joinWord, pureEven, Pi.single_eq_of_ne h]
    have hmul := hprod (pureEven m i d) (pureEven m i 1)
      (by simp [pureEven])
    rw [hjoin] at hmul
    rw [pow_succ, ← ih]
    simpa [CupTable.crossings, pureEven] using hmul.symm

theorem allowance (P : ℕ) (hP : 0 < P) : u P P ≤ P := by
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  have hpow : (P : ℝ) + 1 ≤ (2 : ℝ) ^ P := by
    have hnat : P < 2 ^ P := by
      apply Nat.lt_two_pow_self
    have hle : P + 1 ≤ 2 ^ P := hnat
    exact_mod_cast hle
  have hlog : Real.logb 2 ((P : ℝ) + 1) ≤ (P : ℝ) := by
    change Real.log ((P : ℝ) + 1) / Real.log 2 ≤ (P : ℝ)
    rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
      ← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hbound :
      (P : ℝ) * Real.logb 2 ((P : ℝ) + 1) / (P : ℝ) ≤ (P : ℝ) := by
    rw [div_le_iff₀ hPr]
    exact mul_le_mul_of_nonneg_left hlog hPr.le
  unfold u
  calc
    _ ≤ ⌊(P : ℝ)⌋₊ := Nat.floor_mono hbound
    _ = P := by simp

end RankCriteria.LetterPower

end
