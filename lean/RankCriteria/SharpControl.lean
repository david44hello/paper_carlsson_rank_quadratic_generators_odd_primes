-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpOperators

@[expose] public section
noncomputable section

namespace RankCriteria.SharpControl

open Module

open SharpOperators
variable {k V Y : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

theorem fixed (R F : Submodule k V) (N : Y →ₗ[k] End k V)
    (hm : ∀ y, ∀ r ∈ R, N y r ∈ F)
    (hc : ∀ y z, ∀ r ∈ R, N y (N z r) = N z (N y r))
    (hp : ∀ y, ∀ r ∈ R, ∃ f ∈ F, f - N y f = r)
    (r : R) (h : r.val ∈ LinearMap.range ((restrict R N).flip r)) :
    finrank k R + finrank k (LinearMap.range ((restrict R N).flip r)) ≤ finrank k F := by
  obtain ⟨a,ha⟩ := h
  change N a r = r.val at ha
  let T := (LinearMap.id - N a).comp F.subtype
  have hR : R ≤ LinearMap.range T := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hp a x hx
    exact ⟨⟨y,hy⟩,he⟩
  have hw : LinearMap.range ((restrict R N).flip r) ≤ (LinearMap.ker T).map F.subtype := by
    rintro _ ⟨y,rfl⟩
    refine ⟨⟨N y r, hm _ _ r.property⟩,?_,rfl⟩
    change N y r - N a (N y r) = 0
    rw [hc a y _ r.property, ha, sub_self]
  have h₁ := Submodule.finrank_mono hR
  have h₂ := (Submodule.finrank_mono hw).trans (Submodule.finrank_map_le _ _)
  exact (Nat.add_le_add h₁ h₂).trans T.finrank_range_add_finrank_ker.le

end RankCriteria.SharpControl

end
