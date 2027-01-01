-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicResidue
public import RankCriteria.CyclicInput
public import RankCriteria.CyclicOrbit
public import RankCriteria.CyclicShort
public import RankCriteria.CyclicBounds

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicPreparation

open Module

open WordLevel Grouped CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [Infinite k] [Fintype ι] [FiniteDimensional k V] [FiniteDimensional k R]
    [FiniteDimensional k L]
open CyclicOrbit

set_option maxHeartbeats 1600000 in
theorem prepare (x : R) (B : L →ₗ[k] R)
    (hR : ∀ z : R, ∃ n, z ∈ level x B n)
    (U : Submodule k V)
    (hgen : ∀ S : Submodule k V, U ≤ S → (∀ a : R, ∀ z ∈ S, a • z ∈ S) → S = ⊤)
    (e : ι → R) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (h1 : ∑ i, e i = 1) (hne : ∀ i, ∃ z : V, e i • z ≠ 0)
    (ε : ι → R →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (hi : Function.Injective (fun i => (ε i).toLinearMap.comp B)) (v : L) (hv : B v = 1)
    (q : ℕ) (hx : ∀ z : V, x^q • z = 0)
    (ψ : V →ₗ[k] W) (hu : ∀ z ∈ U, ψ z = 0)
    (hk : ∀ z, ψ z = 0 → ψ (x • z) = 0)
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0) :
    let d := finrank k (LinearMap.ker (action k (V := V) x))
    let w := fun i => finrank k ↥(LinearMap.range (action k (V := V) (e i)) ⊓ LinearMap.ker (action k x))
    ∃ u : V,
    let I : Ideal R := annihilator u
    let T := R ⧸ I
    let φ := Ideal.Quotient.mkₐ k I
    let X := φ x
    let D := φ.toLinearMap.comp B
    let J := Ideal.span ({X} : Set T)
    let C := T ⧸ J
    let π := Ideal.Quotient.mkₐ k J
    ∃ (χ : ι → C →ₐ[k] k) (f : T →ₗ[k] W),
      Submodule.span k (Set.range fun l : List L => (l.map (π.toLinearMap.comp D)).prod) = ⊤ ∧
      Function.Surjective π ∧ (∀ y : T, π y = 0 → ∃ z, y = X*z) ∧
      (∀ i, φ (e i) * φ (e i) = φ (e i)) ∧
      (∀ i j, i ≠ j → φ (e i) * φ (e j) = 0) ∧ (∑ i, φ (e i)) = 1 ∧
      (∀ i t, χ i t = 0 → IsNilpotent (π (φ (e i)) * t)) ∧
      (∀ i, ((χ i).comp π).toLinearMap.comp D = (ε i).toLinearMap.comp B) ∧
      (∀ i, χ i (π (D v)) = 1) ∧ X^q = 0 ∧
      finrank k (T ⧸ LinearMap.range (Algebra.lmul k T X)) ≤ d ∧
      (∑ i, w i) ≤ d ∧
      (∀ i, finrank k (LinearMap.range (Algebra.lmul k C (π (φ (e i))))) ≤ w i) ∧
      (∀ t, f t = 0 → f (X*t) = 0) ∧
      (∀ i, level X D (2^i) ≤ LinearMap.ker (shift f X i)) ∧
      ∀ i j, i ∈ active (fun b => φ (e b)) f X (j+1) ↔
        ∃ z : V, ψ (x^(2^j+2^j) • e i • z) ≠ 0 := by
  intro d w
  obtain ⟨u,hU,heu,hsel⟩ := CyclicInput.select U hgen x q e hne ψ
    (fun z => by rw [hx,map_zero])
  refine ⟨u,?_⟩
  intro I T φ X D J C π
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
  obtain ⟨A,hA,hev,hm⟩ := CyclicOrbit.evaluation (R := R) (k := k) u
  have hX : X^q = 0 := by
    apply hA
    change A (φ x ^ q) = A 0
    rw [← map_pow,hev,hx,map_zero]
  have hχ (i : ι) : ∃ χ : T →ₐ[k] k, ∀ r, χ (φ r) = ε i r :=
    CyclicOrbit.character u (e i) (he i) (heu i) (ε i) (hn i)
  choose α hα using hχ
  obtain ⟨hp,h0,hker,χ,hχ⟩ := CyclicResidue.reduce X ⟨q,hX⟩ α
  have ht (i : ι) (r : R) : χ i (π (φ r)) = ε i r := (hχ i _).trans (hα i r)
  refine ⟨χ,ψ.comp A,?_,hp,hker,?_,?_,?_,?_,?_,?_,hX,?_,?_,?_,?_,?_,?_⟩
  · exact CyclicResidue.span x B hR (π.comp φ) (hp.comp hφ) h0
  · intro i; rw [← map_mul,he]
  · intro i j hij; rw [← map_mul,ho i j hij,map_zero]
  · rw [← map_sum,h1,map_one]
  · intro i t hz
    obtain ⟨y,rfl⟩ := hp t
    obtain ⟨z,rfl⟩ := hφ y
    have hz' : ε i z = 0 := (ht i z).symm.trans hz
    have := (hn i z hz').map (π.comp φ)
    rwa [map_mul] at this
  · intro i
    exact LinearMap.ext (fun y => ht i (B y))
  · intro i
    exact (ht i (B v)).trans (by rw [hv,map_one])
  · exact CyclicBounds.cokernel x φ A hA hm
  · exact CyclicBounds.sum (V := V) (k := k) x e he ho
  · intro i
    exact CyclicBounds.component x (e i) φ A hA hm π hp h0
  · intro t ht'
    change ψ (A (φ x * t)) = 0
    rw [hm]
    exact hk _ ht'
  · exact CyclicShort.vanish x B ψ hk hy u (hu u hU) φ A hev
  · intro i j
    simp only [active, Finset.mem_filter,Finset.mem_univ,true_and]
    change (∃ t : T, ψ (A (φ x ^ (2^j+2^j) * (φ (e i) * t))) ≠ 0) ↔ _
    constructor
    · rintro ⟨t,ht'⟩
      rw [← map_pow,hm,hm] at ht'
      exact ⟨A t,ht'⟩
    · intro ha
      obtain ⟨r,hr⟩ := hsel ((2:ℕ)^j+2^j) i ha
      exact ⟨φ r,by rw [← map_pow,hm,hm,hev]; exact hr⟩

end RankCriteria.CyclicPreparation

end
