-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CharSmall

open Module

variable {k : Type*} [Field k]

theorem nonzero (k : Type*) [Field k] (P d q : ℕ) [CharP k (P+1)]
    (hq : 0 < q) (hd : d ≤ 5*q)
    (hlarge : 560*(q : ℝ)*Real.sqrt q < (P:ℝ)+1) :
    ∀ n : ℕ, 0 < n → n ≤ ⌈Real.sqrt d⌉₊ → (n : k) ≠ 0 := by
  have hq1 : 1 ≤ q := hq
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hq1
  have hsq : 1 ≤ Real.sqrt q := by
    simpa using Real.sqrt_le_sqrt hqr
  have hbound : 5 * q < P + 1 := by
    have hr : 5 * (q : ℝ) < (P : ℝ) + 1 := by
      calc
        5 * (q : ℝ) ≤ 560 * (q : ℝ) := by linarith
        _ ≤ 560 * (q : ℝ) * Real.sqrt q := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hsq
              (show 0 ≤ 560 * (q : ℝ) by positivity)
        _ < (P : ℝ) + 1 := hlarge
    exact_mod_cast hr
  have hd2 : d ≤ (5 * q) ^ 2 := by
    calc
      d ≤ 5 * q := hd
      _ = 5 * q * 1 := (Nat.mul_one _).symm
      _ ≤ 5 * q * (5 * q) := Nat.mul_le_mul_left _ (by omega)
      _ = (5 * q) ^ 2 := (pow_two _).symm
  have hceil : ⌈Real.sqrt d⌉₊ ≤ 5 * q := by
    apply Nat.ceil_le.mpr
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact_mod_cast hd2
  intro n hn hnd hz
  have hdiv : P + 1 ∣ n := (CharP.cast_eq_zero_iff k (P + 1) n).mp hz
  have hlt : n < P + 1 := lt_of_le_of_lt (hnd.trans hceil) hbound
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn hdiv)

end RankCriteria.CharSmall

end
