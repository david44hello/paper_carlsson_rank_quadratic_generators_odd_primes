-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Evaluation

@[expose] public section
noncomputable section

namespace RankCriteria.Complement

open Module

open Evaluation

variable {k D T : Type*} [Field k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private theorem mem_undetected_iff (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (u x : D) :
    x ∈ undetected A u ↔ ∀ η ∈ A, η u x = 0 := by
  unfold undetected
  rw [Submodule.mem_iInf]
  constructor
  · intro h η hη
    exact LinearMap.mem_ker.mp (h ⟨η, hη⟩)
  · intro h η
    exact LinearMap.mem_ker.mpr (h η.val η.property)

private theorem dual_dimension (k V : Type*) [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    finrank k (Dual k V) = finrank k V := by
  classical
  letI : Module.Free k V :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace k V)
  let b := Module.finBasis k V
  exact (b.dualBasis.equiv b (Equiv.refl _)).finrank_eq

private theorem annihilator_dimension (S : Submodule k (Dual k D))
    (U : Submodule k D)
    (hU : ∀ x : D, x ∈ U ↔ ∀ f ∈ S, f x = 0) :
    finrank k S + finrank k U = finrank k D := by
  let e : D →ₗ[k] Dual k S :=
    S.subtype.dualMap.comp (Module.evalEquiv k D).toLinearMap
  have he : Function.Surjective e := by
    have hinj : LinearMap.ker S.subtype = ⊥ := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hx
        apply Subtype.ext
        exact hx
      · rintro rfl
        exact map_zero _
    have hsplit : ∃ r : Dual k D →ₗ[k] S,
        r.comp S.subtype = LinearMap.id := by
      exact LinearMap.exists_leftInverse_of_injective
        (K := k) (V := ↥S) (V' := Dual k D) S.subtype hinj
    obtain ⟨r, hr⟩ := hsplit
    intro φ
    obtain ⟨x, hx⟩ := (Module.evalEquiv k D).surjective (φ.comp r)
    refine ⟨x, ?_⟩
    change ((Module.evalEquiv k D) x).comp S.subtype = φ
    rw [hx]
    change φ.comp (r.comp S.subtype) = φ
    simp [hr]
  have hker : LinearMap.ker e = U := by
    ext x
    rw [LinearMap.mem_ker, hU x]
    constructor
    · intro hx f hf
      exact DFunLike.congr_fun hx (⟨f, hf⟩ : S)
    · intro hx
      apply LinearMap.ext
      intro f
      exact hx f.val f.property
  have hdual : finrank k (Dual k S) = finrank k S :=
    dual_dimension k S
  have hrank := e.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr he, hker] at hrank
  simpa [hdual] using hrank

private theorem joint_annihilator_iff (S : Submodule k (Dual k D))
    (A : Submodule k (D →ₗ[k] D →ₗ[k] k)) (u x : D) :
    (∀ f ∈ S ⊔ A.map (evalForms u), f x = 0) ↔
      (∀ f ∈ S, f x = 0) ∧ x ∈ undetected A u := by
  rw [mem_undetected_iff]
  constructor
  · intro h
    have hs : S ≤ S ⊔ A.map (evalForms u) := le_sup_left
    have ha : A.map (evalForms u) ≤ S ⊔ A.map (evalForms u) := le_sup_right
    refine ⟨fun f hf => h f (hs hf), ?_⟩
    intro η hη
    exact h (evalForms u η) (ha (Submodule.mem_map.mpr ⟨η, hη, rfl⟩))
  · rintro ⟨hs, ha⟩ f hf
    obtain ⟨g, hg, l, hl, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨η, hη, rfl⟩ := Submodule.mem_map.mp hl
    change g x + η u x = 0
    rw [hs g hg, ha η hη, add_zero]

theorem support (X : D →ₗ[k] End k T) (A : Submodule k (D →ₗ[k] D →ₗ[k] k)) (u : D)
    (L : Submodule k D)
    (hdis : Disjoint L (undetected A u))
    (hcover : L ⊔ (LinearMap.ker (productMap X u) ⊓ undetected A u) =
      LinearMap.ker (productMap X u)) :
    (∀ v : L, v ≠ 0 → ∃ η ∈ A, η u v ≠ 0) ∧
      (∀ v : L, X u * X v = 0) ∧
      finrank k L = finrank k ↥(componentsAt X u ⊔ A.map (evalForms u)) -
        finrank k (componentsAt X u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    by_contra! h
    have hm : (v : D) ∈ L ⊓ undetected A u :=
      ⟨v.property, (mem_undetected_iff A u v).mpr h⟩
    rw [hdis.eq_bot] at hm
    apply hv
    apply Subtype.ext
    simpa using hm
  · intro v
    have hle : L ≤ LinearMap.ker (productMap X u) :=
      le_trans le_sup_left (le_of_eq hcover)
    exact LinearMap.mem_ker.mp (hle v.property)
  · have hker (x : D) :
        x ∈ LinearMap.ker (productMap X u) ↔
          ∀ f ∈ componentsAt X u, f x = 0 := by
      rw [LinearMap.mem_ker]
      exact (orthogonal_iff X u x).symm
    have hdimK := annihilator_dimension (componentsAt X u)
      (LinearMap.ker (productMap X u)) hker
    have hdimI := annihilator_dimension
      (componentsAt X u ⊔ A.map (evalForms u))
      (LinearMap.ker (productMap X u) ⊓ undetected A u)
      (by
        intro x
        rw [Submodule.mem_inf, hker x, joint_annihilator_iff])
    have hd : Disjoint L
        (LinearMap.ker (productMap X u) ⊓ undetected A u) :=
      hdis.mono_right inf_le_right
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L
      (LinearMap.ker (productMap X u) ⊓ undetected A u)
    rw [hcover, hd.eq_bot] at hsum
    simp at hsum
    omega

end RankCriteria.Complement

end
