-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.MixedUnit

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

private lemma geometric_inverse (w : End k T) (n : ℕ) :
    ∃ v : End k T, (1 - w) * v = 1 - w ^ n ∧
      ∀ a : End k T, a * w = w * a → a * v = v * a := by
  induction n with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    intro a _
    simp
  | succ n ih =>
    obtain ⟨v, hv, hcomm⟩ := ih
    refine ⟨1 + v * w, ?_, ?_⟩
    · rw [mul_add, mul_one, ← mul_assoc, hv, sub_mul, one_mul, pow_succ]
      abel
    · intro a ha
      rw [mul_add, add_mul, mul_one, one_mul, ← mul_assoc,
        hcomm a ha, mul_assoc, ha, mul_assoc]

theorem normalize (x y K H z : End k T) (c : k) (hc : c ≠ 0)
    (hx : Commute x z) (hy : Commute y z) (hn : IsNilpotent z)
    (h : x*K - K*x - (y*H - H*y) = c • (1 : End k T) + z) :
    ∃ K' H' : End k T, x*K' - K'*x - (y*H' - H'*y) = 1 := by
  let w : End k T := (-c⁻¹) • z
  have hwPow (m : ℕ) : w ^ m = (-c⁻¹) ^ m • z ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ w, ih, pow_succ (-c⁻¹), pow_succ z]
      unfold w
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  obtain ⟨n, hzn⟩ := hn
  obtain ⟨v, hv, hcomm⟩ := geometric_inverse w n
  rw [hwPow n, hzn, smul_zero, sub_zero] at hv
  have hfac : c • (1 : End k T) + z = c • (1 - w) := by
    unfold w
    rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hc,
      neg_smul, one_smul, sub_neg_eq_add]
  let u : End k T := c⁻¹ • v
  have hu : (c • (1 : End k T) + z) * u = 1 := by
    unfold u
    rw [hfac, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hc, one_smul, hv]
  have hcu (a : End k T) (ha : Commute a z) : a * u = u * a := by
    have haw : a * w = w * a := by
      unfold w
      rw [mul_smul_comm, smul_mul_assoc, ha.eq]
    unfold u
    rw [mul_smul_comm, smul_mul_assoc, hcomm a haw]
  refine ⟨K * u, H * u, ?_⟩
  calc
    x * (K * u) - K * u * x - (y * (H * u) - H * u * y) =
        (x * K - K * x - (y * H - H * y)) * u := by
      simp only [sub_mul, mul_assoc, hcu x hx, hcu y hy]
    _ = 1 := by rw [h, hu]

end RankCriteria.MixedUnit

end
