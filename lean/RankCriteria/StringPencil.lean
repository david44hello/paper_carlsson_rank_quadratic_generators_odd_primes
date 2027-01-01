-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.StringPencil

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

theorem varies [Infinite k] (x y : End k T) (hc : Commute x y)
    (t : T) (φ : Dual k T) (n : ℕ)
    (h : φ ((x ^ n) t) ≠ 0) : ∃ a : k, a ≠ 0 ∧ φ (((x + a • y)^n) t) ≠ 0 := by
  have hpoly : ∀ (m : ℕ) (ψ : Dual k T), ∃ p : Polynomial k,
      ∀ a : k, p.eval a = ψ (((x + a • y) ^ m) t) := by
    intro m
    induction m with
    | zero =>
        intro ψ
        exact ⟨Polynomial.C (ψ t), fun a => by simp⟩
    | succ m ih =>
        intro ψ
        obtain ⟨p, hp⟩ := ih (ψ.comp x)
        obtain ⟨q, hq⟩ := ih (ψ.comp y)
        refine ⟨p + Polynomial.X * q, ?_⟩
        intro a
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          hp a, hq a, pow_succ', Module.End.mul_apply]
        simp only [LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
  obtain ⟨p, hp⟩ := hpoly n φ
  have hp0 : p ≠ 0 := by
    intro he
    apply h
    simpa [he] using (hp 0).symm
  by_contra hn
  have he : Polynomial.X * p = (0 : Polynomial k) := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero, hp a]
    by_cases ha : a = 0
    · rw [ha, zero_mul]
    · have hz : φ (((x + a • y) ^ n) t) = 0 := by
        by_contra hne
        exact hn ⟨a, ha, hne⟩
      rw [hz, mul_zero]
  exact (mul_ne_zero Polynomial.X_ne_zero hp0) he

end RankCriteria.StringPencil

end
