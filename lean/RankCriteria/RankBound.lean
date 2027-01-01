-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.RankBound

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- A multiplicity bound at zero forces a lower bound for the
sum of the ranks of the two outer operators. -/
theorem rank_bound (x z K Y : End k T) (q : ℕ)
    (h : finrank k ((x * K + Y * z).maxGenEigenspace 0) ≤ q) :
    finrank k T ≤ finrank k (LinearMap.range x) + finrank k (LinearMap.range z) + q := by
  let f : End k T := x * K + Y * z
  let g : LinearMap.range z →ₗ[k] T := Y.comp (LinearMap.range z).subtype
  have hk : LinearMap.ker f ≤ f.maxGenEigenspace 0 := by
    intro v hv
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simpa using (LinearMap.mem_ker.mp hv)
  have hker : finrank k (LinearMap.ker f) ≤ q :=
    (Submodule.finrank_mono hk).trans h
  have hr : LinearMap.range f ≤ LinearMap.range x ⊔ LinearMap.range g := by
    rintro _ ⟨v, rfl⟩
    let w : LinearMap.range z := ⟨z v, ⟨v, rfl⟩⟩
    exact Submodule.mem_sup.mpr
      ⟨x (K v), ⟨K v, rfl⟩, g w, ⟨w, rfl⟩, rfl⟩
  have hrank := Submodule.finrank_mono hr
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range x) (LinearMap.range g)
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  omega

end RankCriteria.RankBound

end
