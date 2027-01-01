-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ScaleJump

open Module

open Finset

theorem single (b A s r : ℕ) (hb : 0 < b) (hs : 0 < s) (hA : A = 8*s*b)
    (d : ℕ → ℕ) (hm : Monotone d)
    (hg : ∀ j, 2*s ≤ j → j+2*s ≤ A → d (j-2*s)+r*(A+1) ≤ d j) :
    r*A^2 ≤ 8*s*(d A - d (A/2)) := by
  have hstep : 2*s ≤ 2*s*b := by
    calc
      2*s = 2*s*1 := by rw [Nat.mul_one]
      _ ≤ 2*s*b := Nat.mul_le_mul_left _ hb
  have hscale : A = 4 * (2*s*b) := by
    rw [hA]
    ring
  have hsum : ∀ i : ℕ, i ≤ b →
      d (A/2) + i * (r*(A+1)) ≤ d (A/2 + 2*s*i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hi' := ih (by omega)
      have hbound : 2*s*i.succ ≤ 2*s*b :=
        Nat.mul_le_mul_left _ hi
      have heq : 2*s*i.succ = 2*s*i + 2*s := Nat.mul_succ _ _
      have hj := hg (A/2 + 2*s*i.succ) (by omega) (by omega)
      rw [show A/2 + 2*s*i.succ - 2*s = A/2 + 2*s*i by omega] at hj
      rw [Nat.succ_mul i (r*(A+1)), ← Nat.add_assoc]
      exact (Nat.add_le_add hi' (Nat.le_refl (r*(A+1)))).trans hj
  have hfinal := (hsum b le_rfl).trans
    (hm (show A/2 + 2*s*b ≤ A by omega))
  have hdiff : b * (r*(A+1)) ≤ d A - d (A/2) := by
    omega
  calc
    r*A^2 = 8*s*(b*(r*A)) := by
      rw [hA]
      ring
    _ ≤ 8*s*(b*(r*(A+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.le_succ A)))
    _ ≤ 8*s*(d A - d (A/2)) := Nat.mul_le_mul_left _ hdiff

theorem total (N d q : ℕ) (F : ℕ → ℕ) (hm : Monotone F) (h : ∀ j, F j ≤ d*q) :
    (∑ i ∈ range N, (F (2^i) - F (2^i / 2))) ≤ d*q := by
  have hsum : ∀ n : ℕ,
      (∑ i ∈ range n, (F (2^i) - F (2^i / 2))) ≤ F (2^n / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow : (2 : ℕ)^(n+1) / 2 = 2^n := by
        rw [pow_succ]
        omega
      rw [sum_range_succ, hpow]
      have hle : F (2^n / 2) ≤ F (2^n) :=
        hm (Nat.div_le_self _ _)
      omega
  exact (hsum N).trans (h _)

end RankCriteria.ScaleJump

end
