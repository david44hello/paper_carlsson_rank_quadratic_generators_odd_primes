-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SegmentCount

@[expose] public section
noncomputable section

namespace RankCriteria.BlockRoot

open Module

open SegmentCount

theorem root (P s L j r t c : ℕ) (hp : 1 ≤ P) (hj : 1 ≤ j)
    (hr : r ≤ t) (hc : 0 < c) (hs : s+j ≤ c*P)
    (h : j*P^2 + (P-1)*L ≤ r*P + (P-1)*capacity P s (r^2)) :
    (Real.sqrt (1+4*(c:ℝ)*((j:ℝ)*P+L-(L:ℝ)/P))-1)/(2*c) ≤ (t:ℝ) := by
  have hdiv : s/P+1 ≤ c := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have hcap : capacity P s (r^2) ≤ c * t^2 := by
    calc
      _ ≤ s/P * r^2 + r^2 := Nat.add_le_add
        (Nat.mul_le_mul_left _ (min_le_right _ _)) (min_le_right _ _)
      _ = (s/P+1)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul hdiv (Nat.pow_le_pow_left hr _)
  have h₁ := h.trans (Nat.add_le_add (Nat.mul_le_mul_right P hr)
    (Nat.mul_le_mul (show P-1 ≤ P by omega) hcap))
  have h₂ : (j:ℝ)*P^2+((P:ℝ)-1)*L ≤ (t:ℝ)*P+P*((c:ℝ)*t^2) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp]
    exact_mod_cast h₁
  have hP : 0 < (P:ℝ) := by positivity
  have h₃ : (j:ℝ)*P+L-(L:ℝ)/P ≤ (t:ℝ)+(c:ℝ)*t^2 := by
    apply (mul_le_mul_iff_left₀ hP).mp
    rw [sub_mul,div_mul_cancel₀ _ hP.ne']
    linarith
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*c)).mpr
  apply sub_le_iff_le_add.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 4*c)]

end RankCriteria.BlockRoot

end
