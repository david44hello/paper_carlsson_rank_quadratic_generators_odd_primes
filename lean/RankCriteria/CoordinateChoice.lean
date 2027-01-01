-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CoordinateChoice

open Module

variable {k L ι : Type*} [Field k] [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [Fintype ι]

open scoped Classical in
theorem separate (χ : ι → Dual k L) (hi : LinearIndependent k χ) :
    ∃ y : ι → L, ∀ i j, (χ i) (y j) = if i = j then 1 else 0 := by
  let f : (ι →₀ k) →ₗ[k] Dual k L := Finsupp.linearCombination k χ
  have hf : Function.Injective f := hi
  have hs : Function.Surjective f.dualMap := by
    rw [LinearMap.dualMap_surjective_iff]
    exact hf
  have h : ∀ j : ι, ∃ y : L, ∀ i : ι, χ i y = if i = j then 1 else 0 := by
    intro j
    let e : ι → k := fun i => if i = j then 1 else 0
    obtain ⟨g, hg⟩ := hs (Finsupp.linearCombination k e)
    obtain ⟨y, rfl⟩ := (Module.evalEquiv k L).surjective g
    refine ⟨y, fun i => ?_⟩
    have he := DFunLike.congr_fun hg (Finsupp.single i (1 : k))
    change (Finsupp.linearCombination k χ (Finsupp.single i (1 : k))) y =
        Finsupp.linearCombination k e (Finsupp.single i (1 : k)) at he
    simpa only [Finsupp.linearCombination_single, one_smul, e] using he
  choose y hy using h
  exact ⟨y, fun i j => hy j i⟩

end RankCriteria.CoordinateChoice

end
