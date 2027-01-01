-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.FilteredTransfer
public import RankCriteria.ActiveRanks
public import RankCriteria.ImageString
public import RankCriteria.CharSmall
public import RankCriteria.QuotientLength

@[expose] public section
noncomputable section

namespace RankCriteria.Grouped

open Module

open Finset ActiveRanks
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]
variable [Infinite k] {M L : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]

private theorem down (e : ι → T) (f : T →ₗ[k] W) (x : T) : Antitone (active e f x) := by
  classical
  apply antitone_nat_of_succ_le
  intro i b h
  cases i with
  | zero => exact Finset.mem_univ _
  | succ i =>
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    obtain ⟨u,hu⟩ := h
    refine ⟨x^(2^i+2^i)*u, ?_⟩
    rw [mul_left_comm (e b),← mul_assoc, ← pow_add]
    rw [show 2^i+2^i+(2^i+2^i) = 2^(i+1)+2^(i+1) by ring]
    exact hu

theorem kernel (f : T →ₗ[k] W) (x : T)
    (hker : ∀ u, f u = 0 → f (x*u) = 0) (i : ℕ) :
    ∀ u, shift f x i u = 0 → shift f x i (x*u) = 0 := by
  intro u h
  change f (x^(2^i)*(x*u)) = 0
  rw [mul_left_comm]
  exact hker _ h

theorem obstruction (F : ℕ → Submodule k T) (hm : Monotone F)
    (hmul : ∀ i j, ∀ u ∈ F i, ∀ v ∈ F j, u*v ∈ F (i+j))
    (x : T) (hs : ∀ i, ∀ v ∈ F i, x*v ∈ F i)
    (d q : ℕ) (hq : 0 < q) (hx : x^q = 0)
    (hcoker : finrank k (T ⧸ LinearMap.range (Algebra.lmul k T x)) ≤ d)
    (w bin : ι → ℕ) (hw : ∑ b, w b ≤ d) (hb : ∀ b, 2^(bin b) ≤ 2*w b)
    (χ : ι → Dual k L) (e : ι → T) (he : ∀ b, e b * e b = e b)
    (ho : ∀ b c, b ≠ c → e b * e c = 0)
    (f : T →ₗ[k] W) (hker : ∀ u, f u = 0 → f (x*u) = 0)
    (hf : ∀ i, F (2^i) ≤ LinearMap.ker (shift f x i))
    (hsep : ∀ j r : ℕ, 0 < r → ∀ l : Fin r → ι,
      LinearIndependent k (fun b => χ (l b)) → (∀ b, bin (l b) = j) →
      ∃ g u z : T,
        (∀ t : T, ∃ v ∈ F (2*2^j), ∀ b, e (l b) * v = e (l b) * t) ∧
        g ∈ F (2*2^j) ∧ (∀ b, e (l b) * g = e (l b) * (x*z)) ∧
        ∃ v, (1 - ∑ b, e (l b)) * (u*g - 1) = x*v)
    (N : ℕ) (hN : Nat.log 2 q < N) (hbin : ∀ b, bin b < N)
    (P : ℕ) [CharP k (P+1)] (hp : 0 < P) (hd : d ≤ 5*q)
    (hdim : finrank k M ≤ d) (B : L →ₗ[k] End k M)
    (hcomm : ∀ u v, Commute (B u) (B v)) (hn : ∀ u, IsNilpotent (B u))
    (hlarge : 560*(q : ℝ)*Real.sqrt q < (P:ℝ)+1) :
    let D := 2*⌈Real.sqrt d⌉₊+2
    ∃ H : ℕ → Submodule k L, Monotone H ∧
      (∀ j, (∀ u ∈ H j, ∀ β ∈ space χ (active e f x j), β u = 0) ∧
        ∀ l : List L, l.length = D → (∀ u ∈ l, u ∈ H j) → (l.map B).prod = 0) ∧
      ∀ (s h e : ℕ) (degree : Fin s → ℕ) (linear : Fin s → Fin h → ℕ)
        (outside : ℕ → Finset (Fin h)),
        (∀ a, (∑ i, linear i a) ≤ P) →
        (∀ i, (∑ a, linear i a) ≤ degree i) →
        (∀ i, degree i ≤ P+q) →
        (∑ i, degree i) = h * P + e →
        h * P ≤ (∑ i, ∑ a, linear i a) + e →
        (∀ j, (outside j).card ≤ finrank k L - finrank k (H j)) →
        (∀ i, P+1 ≤ degree i → (∑ a ∈ (outside 0)ᶜ, linear i a) ≤ D*q) →
        (∀ j ∈ range (Nat.log 2 q + 1), ∀ i, P+(2*2^j+2) ≤ degree i →
          (∑ a ∈ (outside (j+1))ᶜ, linear i a) ≤ D*q) →
        h ≤ s := by
  classical
  let R := fun j => space χ (active e f x j)
  let r := fun i j => finrank k (space χ (group (active e f x (i+1)) bin j))
  have hR : Antitone R := by
    intro i j hij
    exact Submodule.span_mono (Set.image_mono (show (active e f x j : Set ι) ⊆
      (active e f x i : Set ι) from down e f x hij))
  have hzero : finrank k (R 0) ≤ d := by
    refine (ActiveRanks.bound χ (active e f x 0)).trans ?_
    rw [active,Finset.card_univ]
    have hone : (∑ _b : ι, 1) ≤ ∑ b, w b := by
      apply Finset.sum_le_sum
      intro b _
      have := hb b
      have hpw : 0 < (2:ℕ)^bin b := by positivity
      omega
    simpa using hone.trans hw
  have hr (i j : ℕ) : r i j ≤ GrowthBudget.size bin j := by
    apply (ActiveRanks.bound _ _).trans
    apply Finset.card_le_card
    intro b hb'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb').2⟩
  refine FilteredTransfer.obstruction F hm hmul x ⟨q,hx⟩ hs d q hq
    (QuotientLength.length x d q hx hcoker) w bin hw hb r hr (shift f x) hf ?_ N hN P hp hd
    hdim (CharSmall.nonzero k P d q hq hd hlarge) B hcomm hn R hR hzero
    (fun i _ => ActiveRanks.covers χ (active e f x (i+1)) bin N hbin) hlarge
  intro i j hij hpos
  obtain ⟨l,hl,hli⟩ := ActiveRanks.select χ (group (active e f x (i+1)) bin j)
  have hgrp : ∀ b, bin (l b) = j := fun b => (Finset.mem_filter.mp (hl b)).2
  obtain ⟨g,u,z,hproj,hgs,hg,hrest⟩ := hsep j (r i j) hpos l hli hgrp
  refine ⟨fun b => e (l b),g,u,z,fun b => he _,fun b c h =>
    ho _ _ (fun hh => h (hli.injective (congrArg χ hh))),hproj,hgs,hg,hrest,?_⟩
  intro b
  apply ImageString.length (shift f x i) x (e (l b)) ⟨q,hx⟩ (kernel f x hker i)
  have hb' : l b ∈ active e f x (i+1) := (Finset.mem_filter.mp (hl b)).1
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at hb'
  obtain ⟨v,hv⟩ := hb'
  refine ⟨v,?_⟩
  change f (x^(2^i)*(x^(2^i)*(e (l b)*v))) ≠ 0
  rwa [← mul_assoc,← pow_add]

end RankCriteria.Grouped

end
