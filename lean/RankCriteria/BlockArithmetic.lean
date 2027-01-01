-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SegmentCount

@[expose] public section
noncomputable section

namespace RankCriteria.BlockArithmetic

open Module

open SegmentCount
theorem endpoints (P s a b t j r : ℕ) (hp : 1 ≤ P) (hr : r ≤ t) (hb : b ≤ t^2)
    (h : j*P^2 ≤ r*P + (P-1)*capacity P (min a s) b) :
    j*P^3 ≤ (a+P-1)*(P-1)*t^2 + P^2*t := by
  have hc : P * capacity P (min a s) b ≤ (a+P-1) * t^2 := by
    let u := min a s
    have hu : u ≤ a := min_le_left _ _
    have hd := Nat.div_add_mod u P
    unfold capacity
    by_cases h : u % P = 0
    · change P * (u / P * min P b + min (u % P) b) ≤ _
      rw [h, min_eq_left (Nat.zero_le b), add_zero, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) ((min_le_right _ _).trans hb)
    · calc
        _ ≤ P * (u / P * b + b) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right _ _))
            (min_le_right _ _))
        _ = (P*(u/P)+P)*b := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) hb
  calc
    j*P^3 = (j*P^2)*P := by ring
    _ ≤ (r*P + (P-1)*capacity P (min a s) b)*P := Nat.mul_le_mul_right _ h
    _ = (P-1)*(P*capacity P (min a s) b) + P^2*r := by ring
    _ ≤ (P-1)*((a+P-1)*t^2) + P^2*t :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ hr)
    _ = _ := by ring

end RankCriteria.BlockArithmetic

end
