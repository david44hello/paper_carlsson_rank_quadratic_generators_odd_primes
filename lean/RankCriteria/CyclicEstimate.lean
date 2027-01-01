-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicGrowth
public import RankCriteria.CyclicPreparation

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicEstimate

open Module

open WordLevel Grouped CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [Infinite k] [Fintype ι] [FiniteDimensional k V] [FiniteDimensional k R]
    [FiniteDimensional k L]
open Finset

set_option maxHeartbeats 1600000 in
theorem increments (x : R) (B : L →ₗ[k] R)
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
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0) (hq : 0 < q) :
    let d := finrank k (LinearMap.ker (action k (V := V) x))
    let w := fun i => finrank k ↥(LinearMap.range (action k (V := V) (e i)) ⊓ LinearMap.ker (action k x))
    ∃ G : ℕ → ℕ, (∀ N, ∑ i ∈ range N, G i ≤ d*q) ∧
      ∀ i j r : ℕ, j+3 ≤ i → ∀ l : Fin r → ι,
        LinearIndependent k (fun b => (ε (l b)).toLinearMap.comp B) →
        (∀ b, ∃ z : V, ψ (x^(2^i+2^i) • e (l b) • z) ≠ 0) → (∀ b, w (l b) ≤ 2^j) →
        r * (2^i)^2 ≤ 8 * 2^j * G i := by
  classical
  intro d w
  obtain ⟨u,h⟩ := CyclicPreparation.prepare x B hR U hgen e he ho h1 hne ε hn hi v hv q hx ψ hu hk hy
  let I : Ideal R := CyclicOrbit.annihilator u
  let T := R ⧸ I
  let φ := Ideal.Quotient.mkₐ k I
  let X := φ x
  let D := φ.toLinearMap.comp B
  let J := Ideal.span ({X} : Set T)
  let C := T ⧸ J
  let π := Ideal.Quotient.mkₐ k J
  obtain ⟨χ,f,hg,hp',hk',he',ho',h1',hn',ht,hv',hx',hc,hw,hwidth,hker,hf,hact⟩ := h
  have hχ : (fun i => ((χ i).comp π).toLinearMap.comp D) = fun i => (ε i).toLinearMap.comp B :=
    funext ht
  have hi' : Function.Injective (fun i => ((χ i).comp π).toLinearMap.comp D) := hχ.symm ▸ hi
  obtain ⟨G,hG,hbound⟩ := CyclicGrowth.increments X D π hg hp' hk' (fun i => φ (e i)) he' ho' h1' χ hn' hi'
    v hv' d q hq hx' hc w hw hwidth f hker hf
  refine ⟨G,hG,?_⟩
  intro i j r hij l hl ha hsmall
  apply hbound i j r hij l _ (fun b => (hact _ _).mpr (ha b)) hsmall
  have hsame : (fun b => ((χ (l b)).comp π).toLinearMap.comp D) =
      fun b => (ε (l b)).toLinearMap.comp B := funext fun b => ht (l b)
  rw [hsame]
  exact hl

end RankCriteria.CyclicEstimate

end
