-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicAverage

open Module

variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V]

/-- Average a primitive over a cyclic symmetry of order P. -/
theorem primitive (P : ℕ) (hP : (P : k) ≠ 0) (S : End k U) (T : End k V)
    (hS : S^P = 1) (d : U →ₗ[k] V) (hc : ∀ x, d (S x) = T (d x))
    (A : Submodule k U) (hA : ∀ x ∈ A, S x ∈ A)
    (x : V) (hx : T x = x) (hy : ∃ y ∈ A, d y = x) :
    ∃ y ∈ A, S y = y ∧ d y = x := by
  obtain ⟨y, hyA, hdy⟩ := hy
  have hstep (i : ℕ) : (S ^ (i + 1)) y = S ((S ^ i) y) := by
    rw [pow_succ', Module.End.mul_apply]
  have horbit (i : ℕ) : (S ^ i) y ∈ A ∧ d ((S ^ i) y) = x := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact ⟨hyA, hdy⟩
    | succ i ih =>
      rw [hstep]
      exact ⟨hA _ ih.1, by rw [hc, ih.2, hx]⟩
  have hshift (n : ℕ) :
      S (∑ i ∈ Finset.range n, (S ^ i) y) + y =
        (∑ i ∈ Finset.range n, (S ^ i) y) + (S ^ n) y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, hstep, add_right_comm, ih]
  have hfix :
      S (∑ i ∈ Finset.range P, (S ^ i) y) =
        ∑ i ∈ Finset.range P, (S ^ i) y := by
    have h := hshift P
    rw [hS, Module.End.one_apply] at h
    exact add_right_cancel h
  have hd (i : ℕ) : d ((S ^ i) y) = x := (horbit i).2
  refine ⟨(P : k)⁻¹ • (∑ i ∈ Finset.range P, (S ^ i) y), ?_, ?_, ?_⟩
  · exact A.smul_mem _ (A.sum_mem fun i _ => (horbit i).1)
  · rw [map_smul, hfix]
  · rw [map_smul, map_sum]
    simp only [hd, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hP, one_smul]

end RankCriteria.CyclicAverage

end
