-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordLevel

@[expose] public section
noncomputable section

namespace RankCriteria.OrthogonalLift

open Module

open WordLevel
variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]
variable {C ι : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C] [Fintype ι]

theorem combine (x : T) (B : L →ₗ[k] T) (π : T →ₐ[k] C)
    (e : ι → C) (s : ℕ)
    (h : ∀ i (t : C), ∃ v ∈ level x B s, e i * π v = e i * t)
    (hy : ∀ i, ∃ u ∈ level x B s, ∃ b, e i * (π u * b - 1) = 0 ∧
      ∀ j, j ≠ i → e j * π u = 0) :
    ∀ t : C, ∃ v ∈ level x B (2*s), ∀ i, e i * π v = e i * t := by
  classical
  intro t
  have hlocal : ∀ i, ∃ w ∈ level x B (2*s),
      e i * π w = e i * t ∧ ∀ j, j ≠ i → e j * π w = 0 := by
    intro i
    obtain ⟨u, hu, b, hb, hzero⟩ := hy i
    obtain ⟨v, hv, heq⟩ := h i (b * t)
    refine ⟨u * v, ?_, ?_, ?_⟩
    · rw [two_mul]
      exact (WordLevel.filtered x B).2.2.2.2 s s u hu v hv
    · rw [mul_sub, mul_one, sub_eq_zero] at hb
      rw [map_mul, mul_left_comm (e i) (π u), heq,
        mul_left_comm (π u) (e i), ← mul_assoc (π u) b t,
        ← mul_assoc, hb]
    · intro j hji
      rw [map_mul, ← mul_assoc, hzero j hji, zero_mul]
  choose w hw using hlocal
  refine ⟨∑ i, w i, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ => (hw i).1
  · intro j
    rw [map_sum, Finset.mul_sum, Finset.sum_eq_single j]
    · exact (hw j).2.1
    · intro i _ hij
      exact (hw i).2.2 j (Ne.symm hij)
    · intro hj
      exact (hj (Finset.mem_univ j)).elim

end RankCriteria.OrthogonalLift

end
