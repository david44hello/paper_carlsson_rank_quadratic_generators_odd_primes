-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.ReducedAction
public import RankCriteria.ScalarPart
public import RankCriteria.PowerCut

@[expose] public section
noncomputable section

namespace RankCriteria.LiftCut

open Module

open ScalarPart CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [FiniteDimensional k V] [Fintype ι]

theorem nil (x : R) (B : L →ₗ[k] R) (e : ι → R) (ε : ι → R →ₐ[k] k)
    (h1 : ∑ i, e i = 1) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (q : ℕ) (hx : ∀ z : V, x^q • z = 0) :
    let S := LinearMap.range (action k (V := V) x)
    let M := V ⧸ S
    finrank k M = finrank k (LinearMap.ker (action k (V := V) x)) ∧
    ∃ A : L →ₗ[k] End k M, (∀ y z, Commute (A y) (A z)) ∧ (∀ y, IsNilpotent (A y)) ∧
      ∀ (H : Submodule k L) (d : ℕ),
        (∀ l : List L, l.length = d → (∀ u ∈ l, u ∈ H) → (l.map A).prod = 0) →
        ∀ l : List L, l.length = d*q → (∀ u ∈ l, u ∈ H) →
          ∀ z : V, (l.map (residueFree B e ε)).prod • z = 0 := by
  intro S M
  obtain ⟨hM,F,hF⟩ := ReducedAction.reduce (k := k) (V := V) x
  let N := residueFree B e ε
  refine ⟨hM,F.toLinearMap.comp N,?_,fun y => (ScalarPart.nil B e ε h1 hn y).map F,?_⟩
  · intro y z
    exact (Commute.all (N y) (N z)).map F
  · intro H d hcut
    apply PowerCut.repeated x N H d q hx
    intro l hlen hl z
    have h : F (l.map N).prod = 0 := by
      rw [map_list_prod,List.map_map]
      exact hcut _ hlen hl
    have hz : S.mkQ ((l.map N).prod • z) = 0 := by
      rw [← hF, h]; rfl
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero S).mp hz
    exact ⟨u,hu.symm⟩

theorem vanish (B : L →ₗ[k] R) (e : ι → R) (ε : ι → R →ₐ[k] k)
    (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (h1 : ∑ i, e i = 1)
    (l : List L) (hkill : ∀ z : V, (l.map (residueFree B e ε)).prod • z = 0)
    (f : V →ₗ[k] W) (hsel : ∀ i, (∃ z : V, f (e i • z) ≠ 0) → ∀ y ∈ l, ε i (B y) = 0) :
    ∀ z : V, f ((l.map B).prod • z) = 0 := by
  intro z
  have hs : (l.map B).prod • z = ∑ i, e i • (l.map B).prod • z := by
    rw [← Finset.sum_smul,h1,one_smul]
  rw [hs,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_contra h
  have ht := ScalarPart.agree B e ε ho i l (hsel i ⟨_,h⟩)
  apply h
  rw [← mul_smul,ht,mul_smul,hkill,smul_zero,map_zero]

end RankCriteria.LiftCut

end
