-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SplitImage

open Module

variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]

theorem rank (S : Submodule k T) (e : ι → T) (he : ∀ i, e i * e i = e i) (hd : ∀ i j, i ≠ j → e i * e j = 0)
    (hproj : ∀ u : T, ∃ v ∈ S, ∀ i, e i * v = e i * u)
    (f : T →ₗ[k] W) (a : ℕ)
    (h : ∀ i, a ≤ finrank k (LinearMap.range (f.comp (Algebra.lmul k T (e i))))) :
    Fintype.card ι * a ≤ finrank k (S.map
      (LinearMap.pi fun i => f.comp (Algebra.lmul k T (e i)))) := by
  classical
  let g : ι → T →ₗ[k] W := fun i => f.comp (Algebra.lmul k T (e i))
  let F : T →ₗ[k] (ι → W) := LinearMap.pi g
  let R : ι → Submodule k W := fun i => LinearMap.range (g i)
  haveI hR (i : ι) : FiniteDimensional k (R i) := by
    change FiniteDimensional k (LinearMap.range (g i))
    infer_instance
  have hmem (w : ∀ i, R i) : (fun i => (w i : W)) ∈ S.map F := by
    have hw : ∀ i, ∃ t : T, g i t = (w i : W) := by
      intro i
      exact LinearMap.mem_range.mp (w i).property
    choose t ht using hw
    obtain ⟨v, hv, hv'⟩ := hproj (∑ i, e i * t i)
    refine Submodule.mem_map.mpr ⟨v, hv, ?_⟩
    funext i
    change f (e i * v) = (w i : W)
    rw [hv' i, Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, he i]
      exact ht i
    · intro j _ hji
      rw [← mul_assoc, hd i j (Ne.symm hji), zero_mul]
    · simp
  let L : (∀ i, R i) →ₗ[k] S.map F :=
    { toFun := fun w => ⟨fun i => (w i : W), hmem w⟩
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  have hL : Function.Injective L := by
    intro x y hxy
    funext i
    apply Subtype.ext
    exact congrArg (fun z : S.map F => (z : ι → W) i) hxy
  change Fintype.card ι * a ≤ finrank k (S.map F)
  calc
    Fintype.card ι * a = ∑ _i : ι, a := by simp
    _ ≤ ∑ i, finrank k (R i) := by
      apply Finset.sum_le_sum
      intro i _
      exact h i
    _ = finrank k (∀ i, R i) := by
      rw [Module.finrank_pi_fintype]
    _ ≤ finrank k (S.map F) := by
      apply LinearMap.finrank_le_finrank_of_injective
      exact hL

end RankCriteria.SplitImage

end
