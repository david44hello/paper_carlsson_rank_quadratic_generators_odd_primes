-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Evaluation

open Module

variable {k D T : Type*} [Field k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private theorem rangeRestrict_onto {W : Type*} [AddCommGroup W] [Module k W]
    (f : D →ₗ[k] W) :
    Function.Surjective f.rangeRestrict := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  exact ⟨x, Subtype.ext hx⟩

private theorem dual_range_restrict {W : Type*} [AddCommGroup W] [Module k W]
    (f : D →ₗ[k] W) :
    LinearMap.range f.dualMap = LinearMap.range f.rangeRestrict.dualMap := by
  obtain ⟨r, hr⟩ : ∃ r : W →ₗ[k] ↥(LinearMap.range f),
      r.comp (LinearMap.range f).subtype = LinearMap.id := by
    apply LinearMap.exists_leftInverse_of_injective
    apply LinearMap.ker_eq_bot.mpr
    intro x y h
    exact Subtype.ext h
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact ⟨g.comp (LinearMap.range f).subtype, rfl⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨g.comp r, ?_⟩
    apply LinearMap.ext
    intro x
    have hx : r (f x) = f.rangeRestrict x :=
      DFunLike.congr_fun hr (f.rangeRestrict x)
    exact congrArg g hx

private theorem dual_range_finrank {W : Type*} [AddCommGroup W] [Module k W]
    (f : D →ₗ[k] W) :
    finrank k (LinearMap.range f.dualMap) = finrank k (LinearMap.range f) := by
  classical
  have hinj : Function.Injective f.rangeRestrict.dualMap := by
    intro g h hgh
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := rangeRestrict_onto f z
    exact DFunLike.congr_fun hgh x
  rw [dual_range_restrict]
  calc
    finrank k (LinearMap.range f.rangeRestrict.dualMap) =
        finrank k (Dual k ↥(LinearMap.range f)) :=
      (LinearEquiv.ofInjective f.rangeRestrict.dualMap hinj).finrank_eq.symm
    _ = finrank k (LinearMap.range f) :=
      (Module.finBasis k ↥(LinearMap.range f)).toDualEquiv.finrank_eq.symm

private theorem mem_dual_range_of_vanishes {W : Type*}
    [AddCommGroup W] [Module k W]
    (f : D →ₗ[k] W) (φ : Dual k D)
    (h : ∀ x : D, f x = 0 → φ x = 0) :
    φ ∈ LinearMap.range f.dualMap := by
  rw [dual_range_restrict]
  obtain ⟨s, hs⟩ : ∃ s : ↥(LinearMap.range f) →ₗ[k] D,
      f.rangeRestrict.comp s = LinearMap.id := by
    apply LinearMap.exists_rightInverse_of_surjective
    simpa only [LinearMap.range_eq_top] using rangeRestrict_onto f
  refine ⟨φ.comp s, ?_⟩
  apply LinearMap.ext
  intro x
  change φ (s (f.rangeRestrict x)) = φ x
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h
  rw [map_sub, sub_eq_zero]
  have hx : f.rangeRestrict (s (f.rangeRestrict x)) = f.rangeRestrict x :=
    DFunLike.congr_fun hs (f.rangeRestrict x)
  exact congrArg (fun z : ↥(LinearMap.range f) => (z : W)) hx

/-- Transposition identifies the dimension of the component evaluations
with the rank of multiplication by the given operator. -/
theorem rank_components (X : D →ₗ[k] End k T) (u : D) :
    finrank k (componentsAt X u) = finrank k (LinearMap.range (productMap X u)) := by
  exact dual_range_finrank (productMap X u)

/-- The annihilator of the evaluated components is precisely the kernel. -/
theorem orthogonal_iff (X : D →ₗ[k] End k T) (u y : D) :
    (∀ f ∈ componentsAt X u, f y = 0) ↔ X u * X y = 0 := by
  classical
  let p := productMap X u
  change (∀ f ∈ LinearMap.range p.dualMap, f y = 0) ↔ p y = 0
  constructor
  · intro h
    let b := Module.finBasis k (End k T)
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    exact h (p.dualMap (b.coord i)) ⟨b.coord i, rfl⟩
  · intro hy f hf
    obtain ⟨g, rfl⟩ := hf
    change g (p y) = 0
    rw [hy, map_zero]

/-- An increase in the joint evaluation dimension gives a detected direction
in that kernel. -/
theorem detected (X : D →ₗ[k] End k T) (u : D)
    (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (hg : finrank k (componentsAt X u) <
      finrank k ↥(componentsAt X u ⊔ A.map (evalForms u))) :
    ∃ η ∈ A, ∃ y : D, X u * X y = 0 ∧ η u y ≠ 0 := by
  by_contra h
  have hle : A.map (evalForms u) ≤ componentsAt X u := by
    rintro _ ⟨η, hη, rfl⟩
    apply mem_dual_range_of_vanishes (productMap X u)
    intro y hy
    change η u y = 0
    by_contra hne
    exact h ⟨η, hη, y, hy, hne⟩
  rw [sup_eq_left.mpr hle] at hg
  exact (lt_irrefl _) hg

end RankCriteria.Evaluation

end
