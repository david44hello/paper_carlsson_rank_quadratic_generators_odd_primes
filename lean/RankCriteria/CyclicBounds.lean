-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicSum
public import RankCriteria.CyclicWidth
public import RankCriteria.CyclicAction

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicBounds

open Module

open CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable {T C : Type*} [CommRing T] [Algebra k T] [CommRing C] [Algebra k C]
variable [FiniteDimensional k V] [FiniteDimensional k T] [Fintype ι]

theorem sum (x : R) (e : ι → R)
    (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0) :
    ∑ i, finrank k ↥(LinearMap.range (action k (V := V) (e i)) ⊓ LinearMap.ker (action k x)) ≤
      finrank k (LinearMap.ker (action k (V := V) x)) := by
  apply CyclicSum.width
  · intro i
    ext z
    change e i • e i • z = e i • z
    rw [← mul_smul,he]
  · intro i j hij
    ext z
    change e i • e j • z = 0
    rw [← mul_smul, ho i j hij,zero_smul]

theorem cokernel (x : R) (φ : R →ₐ[k] T) (A : T →ₗ[k] V) (ha : Function.Injective A)
    (hm : ∀ r t, A (φ r * t) = r • A t) :
    finrank k (T ⧸ LinearMap.range (Algebra.lmul k T (φ x))) ≤
      finrank k (LinearMap.ker (action k (V := V) x)) := by
  let X := Algebra.lmul k T (φ x)
  have inj : LinearMap.ker X ≤ (LinearMap.ker (action k (V := V) x)).comap A := by
    intro t ht
    change x • A t = 0
    rw [← hm]
    exact (congrArg A (show φ x * t = 0 from ht)).trans (map_zero _)
  let f : LinearMap.ker X →ₗ[k] LinearMap.ker (action k (V := V) x) := A.restrict inj
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (ha (congrArg Subtype.val e))
  have hi := LinearMap.finrank_le_finrank_of_injective hf
  have h₁ := LinearMap.finrank_range_add_finrank_ker X
  have h₂ := (LinearMap.range X).finrank_quotient_add_finrank
  change finrank k (T ⧸ LinearMap.range X) ≤ _
  omega

theorem component (x e : R) (φ : R →ₐ[k] T) (A : T →ₗ[k] V) (ha : Function.Injective A)
    (hm : ∀ r t, A (φ r * t) = r • A t)
    (π : T →ₐ[k] C) (hp : Function.Surjective π) (hx : π (φ x) = 0) :
    finrank k (LinearMap.range (Algebra.lmul k C (π (φ e)))) ≤
      finrank k ↥(LinearMap.range (action k (V := V) e) ⊓ LinearMap.ker (action k x)) := by
  let S := LinearMap.range (Algebra.lmul k T (φ e))
  have h : LinearMap.range (Algebra.lmul k C (π (φ e))) = S.map π.toLinearMap := by
    ext z
    constructor
    · rintro ⟨c,rfl⟩
      obtain ⟨t,rfl⟩ := hp c
      exact ⟨φ e * t,⟨t,rfl⟩,map_mul π _ _⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨π t,(map_mul π _ _).symm⟩
  rw [h]
  refine CyclicWidth.width (Algebra.lmul k T (φ x)) π.toLinearMap A ha (action k x)
    (hm x) ?_ S _ ?_ ?_
  · intro t
    change π (φ x * t) = 0
    rw [map_mul,hx,zero_mul]
  · rintro _ ⟨t,rfl⟩
    exact ⟨φ x * t,mul_left_comm _ _ _⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨A t,(hm e t).symm⟩

end RankCriteria.CyclicBounds

end
