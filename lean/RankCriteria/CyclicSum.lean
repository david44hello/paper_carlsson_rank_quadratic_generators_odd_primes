-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicSum

open Module

variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [FiniteDimensional k V] [Fintype ι]

theorem width (X : End k V) (e : ι → End k V)
    (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0) :
    ∑ i, finrank k ↥(LinearMap.range (e i) ⊓ LinearMap.ker X) ≤
      finrank k (LinearMap.ker X) := by
  classical
  let U : ι → Submodule k V := fun i =>
    LinearMap.range (e i) ⊓ LinearMap.ker X
  let f : (∀ i, ↥(U i)) →ₗ[k] ↥(LinearMap.ker X) :=
    { toFun := fun v =>
        ⟨∑ i, (v i : V), by
          rw [LinearMap.mem_ker, map_sum]
          exact Finset.sum_eq_zero fun i _ =>
            LinearMap.mem_ker.mp (v i).property.2⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        change (∑ i, ((v i : V) + (w i : V))) =
          (∑ i, (v i : V)) + ∑ i, (w i : V)
        rw [Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        apply Subtype.ext
        change (∑ i, a • (v i : V)) = a • ∑ i, (v i : V)
        rw [Finset.smul_sum] }
  have hproj (v : ∀ i, ↥(U i)) (i : ι) :
      e i (f v : V) = (v i : V) := by
    change e i (∑ j, (v j : V)) = (v i : V)
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (v i).property.1
      rw [← hz]
      exact DFunLike.congr_fun (he i) z
    · intro j _ hji
      obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (v j).property.1
      rw [← hz]
      exact DFunLike.congr_fun (ho i j (Ne.symm hji)) z
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hf : Function.Injective f := by
    intro v w hvw
    funext i
    apply Subtype.ext
    rw [← hproj v i, ← hproj w i, hvw]
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype] at h
  exact h

end RankCriteria.CyclicSum

end
