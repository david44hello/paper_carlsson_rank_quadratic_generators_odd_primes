-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MaxRank
public import RankCriteria.PairRelation
public import RankCriteria.Disjoint
public import RankCriteria.Evaluation

@[expose] public section
noncomputable section

namespace RankCriteria.Strict

open Module

open Evaluation

variable {k D T : Type*} [Field k] [Infinite k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- When the alternating evaluations increase the maximal dimension,
the orthogonal space of the symmetric evaluations consists precisely
of directions annihilating all products. -/
theorem strict (X : D →ₗ[k] End k T) (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    (hc : ∀ a b, Commute (X a) (X b))
    (ha : ∀ η ∈ A, ∀ a, η a a = 0)
    (hm : ∀ η ∈ A, ∃ Y : D →ₗ[k] End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (u : D) (hmax : ∀ b, finrank k (componentsAt X b) ≤ finrank k (componentsAt X u))
    (hg : finrank k (componentsAt X u) < finrank k ↥(componentsAt X u ⊔ A.map (evalForms u))) :
    ∀ y, (∀ f ∈ componentsAt X u, f y = 0) ↔ ∀ b, X y * X b = 0 := by
  obtain ⟨η, hη, v, hv, hdet⟩ := detected X u A hg
  obtain ⟨Y, hY⟩ := hm η hη
  have hmax' : ∀ b, finrank k (LinearMap.range (productMap X b)) ≤
      finrank k (LinearMap.range (productMap X u)) := by
    simpa only [rank_components] using hmax
  have killed (y : D) (hy : X u * X y = 0) (hny : η u y ≠ 0) :
      ∀ b, X y * X b = 0 := by
    have hsub : ∀ b, ∃ a, X y * X b = X u * X a := by
      intro b
      have hr := MaxRank.map_ker_le_range_of_max_finrank (productMap X) u hmax' b
      have hy' : y ∈ LinearMap.ker (productMap X u) := hy
      obtain ⟨a, ha'⟩ := hr (Submodule.mem_map_of_mem hy')
      exact ⟨a, (hc y b).eq.trans ha'.symm⟩
    exact Disjoint.separate X u y η (ha η hη) hny h₂ h₃ hy ((hc y u).eq.trans hy)
      hsub (X u * Y y + Y u * X y) (PairRelation.pair X Y η hc hY u y hy)
  intro y
  rw [orthogonal_iff]
  constructor
  · intro hy b
    by_cases hny : η u y = 0
    · have hz := killed (y + v) (by rw [map_add, mul_add, hy, hv, zero_add])
        (by rw [map_add, hny, zero_add]; exact hdet) b
      rwa [map_add, add_mul, killed v hv hdet b, add_zero] at hz
    · exact killed y hy hny b
  · exact fun hy => (hc u y).eq.trans (hy u)

end RankCriteria.Strict

end
