-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpSelection
public import RankCriteria.SharpIsotropic
public import RankCriteria.SharpCount
public import RankCriteria.SharpCommute
public import RankCriteria.SharpPair

@[expose] public section
noncomputable section

namespace RankCriteria.SharpSupport

open Module

open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]
open SharpForms SharpOperators

set_option maxHeartbeats 1800000 in
theorem bound [Infinite k] (h2 : (2 : k) ≠ 0) (S A : Submodule k (D →ₗ[k] Dual k D))
    (hs : ∀ B ∈ S, ∀ x y, B x y = B y x)
    (ha : ∀ B ∈ A, ∀ x, B x x = 0)
    (hne : A ≠ ⊥) (hp : pairs S A)
    (b : ℕ) (hb : ∀ x, finrank k (values S x) ≤ b)
    (hb' : ∃ x, finrank k (values S x) = b) :
    2 ≤ b ∧ dimension A ≤ (b+1)^2/4 ∧
    ∃ H : Submodule k D, finrank k D + 1 = finrank k H + b ∧
      ∀ B ∈ A, ∀ y ∈ H, ∀ z ∈ H, B y z = 0 := by
  obtain ⟨u,hmax,⟨Q,hQ,hne'⟩,⟨T,hT,hn⟩⟩ := SharpSelection.choose h2 S A hs ha hne hp
  obtain ⟨w,hw⟩ := hb'
  let E := values S u
  let R := values A u
  let K := E.dualCoannihilator
  let F := E ⊓ LinearMap.ker (Dual.eval k D u)
  have hdim : finrank k E = b := (hb u).antisymm (hw.ge.trans (hmax w))
  have hT' : ∃ f ∈ E, (f : Dual k D) u ≠ 0 := ⟨T u,⟨T,hT,rfl⟩,hn⟩
  have hF : finrank k F + 1 = b := (SharpIsotropic.codim E u hT').trans hdim
  have hsub := (SharpPair.inclusion S A).mp hp
  have hr : R ≤ F := by
    rintro _ ⟨B,hB,rfl⟩
    exact ⟨hsub u ⟨B,hB,rfl⟩,ha B hB u⟩
  have hpos : 0 < finrank k F := by
    have ht : Q u ∈ F := hr ⟨Q,hQ,rfl⟩
    haveI : Nontrivial F := ⟨⟨(⟨Q u,ht⟩ : F),0,fun h => hne' (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos (R := k) (M := ↥F)
  obtain ⟨P,hP,hl⟩ := SharpPair.lift S u
  let N : K →ₗ[k] End k (Dual k D) := P.flip.comp K.subtype
  have hminus (B) (hB : B ∈ A) (y : K) : B y.val = - N y (B u) :=
    SharpForms.minus S A hs ha hsub u hmax P hP hl B hB y y.property
  have hm (y : K) : ∀ r ∈ R, N y r ∈ F := by
    rintro _ ⟨B,hB,rfl⟩
    exact SharpForms.maps S A hs ha hsub u hmax P hP hl h2 B hB _ y.property
  have hcount : 4*finrank k (LinearMap.range (restrict R N)) ≤ (finrank k F)^2 := by
    apply SharpCount.count R F hr N hm
    · rintro y z _ ⟨B,hB,rfl⟩
      exact SharpCommute.commute S A hs ha hsub u hmax P hP hl h2 B hB _ _ y.property z.property
    · rintro y _ ⟨B,hB,rfl⟩
      exact SharpCommute.prescribed S A hs ha hsub u hmax P hP hl h2 B hB _ y.property
  have hker : (LinearMap.ker (restrict R N)).map K.subtype ≤ radical A := by
    rintro _ ⟨y,hy,rfl⟩ B hB
    have he : N y (B u) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hy) (⟨B u,⟨B,hB,rfl⟩⟩ : R)
    change B y.val = 0
    rw [hminus B hB y,he,neg_zero]
  have hk := Submodule.finrank_mono hker
  rw [← ((LinearMap.ker (restrict R N)).equivMapOfInjective K.subtype K.subtype_injective).finrank_eq] at hk
  have hsum := LinearMap.finrank_range_add_finrank_ker (K := k) (V := K) (V₂ := R →ₗ[k] Dual k D) (restrict R N)
  have hk' : finrank k D ≤ finrank k K + b := by
    have hh : finrank k E + finrank k K = finrank k D := SharpIsotropic.coannihilator_dim E
    omega
  refine ⟨by omega,?_,?_⟩
  · have eq : (b+1)^2 = (finrank k F)^2 + 4*b := by rw [← hF]; ring
    unfold dimension
    omega
  · rw [← hdim]
    apply SharpIsotropic.subspace E u hT' A ha (hsub u)
    rintro y hy _ ⟨B,hB,rfl⟩
    change B y ∈ E
    have he : B y = -N (⟨y,hy⟩ : K) (B u) := hminus B hB (⟨y,hy⟩ : K)
    rw [he,← neg_one_smul k]
    exact E.smul_mem _ (hm _ (B u) ⟨B,hB,rfl⟩).1

end RankCriteria.SharpSupport

end
