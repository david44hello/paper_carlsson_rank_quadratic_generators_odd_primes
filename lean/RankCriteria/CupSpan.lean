-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CupSpan

open Module

variable {k V U α : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U]

private theorem span_representation (b : Finset α) (v : α → V) (z : V)
    (hz : z ∈ Submodule.span k (v '' (b : Set α))) :
    ∃ c : α → k, z = ∑ i ∈ b, c i • v i := by
  classical
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : i ∈ b := hi
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem i hi']
    · simp
    · intro j _ hji
      simp [hji]
  | zero =>
    exact ⟨fun _ => 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨c, rfl⟩ := ihx
    obtain ⟨d, rfl⟩ := ihy
    refine ⟨fun i => c i + d i, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
  | smul a x _ ih =>
    obtain ⟨c, rfl⟩ := ih
    refine ⟨fun i => a * c i, ?_⟩
    simp only [Finset.smul_sum, mul_smul]

theorem recover (b : Finset α) (v : α → V) (S : Submodule k V) (P : α → Prop)
    (hgen : Submodule.span k (v '' (b : Set α)) = ⊤)
    (hin : ∀ i ∈ b, P i → v i ∈ S)
    (hout : ∀ i ∈ b, ¬ P i → ∃ f : V →ₗ[k] U, S ≤ LinearMap.ker f ∧
      f (v i) ≠ 0 ∧ ∀ j ∈ b, j ≠ i → f (v j) = 0) :
    S = Submodule.span k (v '' {i | i ∈ b ∧ P i}) := by
  classical
  apply le_antisymm
  · intro z hz
    have hz' : z ∈ Submodule.span k (v '' (b : Set α)) := by
      rw [hgen]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := span_representation b v z hz'
    rw [hc]
    refine Submodule.sum_mem _ ?_
    intro i hi
    by_cases hPi : P i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨hi, hPi⟩, rfl⟩)
    · obtain ⟨f, hS, hne, hoff⟩ := hout i hi hPi
      have hzero : c i • f (v i) = 0 := by
        calc
          c i • f (v i) = f (c i • v i) := (map_smul f _ _).symm
          _ = ∑ j ∈ b, f (c j • v j) := by
            symm
            apply Finset.sum_eq_single_of_mem i hi
            intro j hj hji
            rw [map_smul, hoff j hj hji, smul_zero]
          _ = f z := by rw [hc, map_sum]
          _ = 0 := hS hz
      have hci : c i = 0 := (smul_eq_zero.mp hzero).resolve_right hne
      rw [hci, zero_smul]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, ⟨hi, hPi⟩, rfl⟩
    exact hin i hi hPi

end RankCriteria.CupSpan

end
