-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.GrowthBudget
public import RankCriteria.CutBudget
public import RankCriteria.Incidence
public import RankCriteria.SlotScale

@[expose] public section
noncomputable section

namespace RankCriteria.FilteredTransfer

open Module

open Finset GrowthBudget Slots
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]
variable [Infinite k] {M L : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]

/-- In the range of the numerical criterion one common flag rules out
all short surviving terms with the specified degree and incidence data. -/
theorem obstruction (F : ℕ → Submodule k T) (hm : Monotone F)
    (hmul : ∀ i j, ∀ u ∈ F i, ∀ v ∈ F j, u*v ∈ F (i+j))
    (x : T) (hx : IsNilpotent x) (hs : ∀ i, ∀ v ∈ F i, x*v ∈ F i)
    (d q : ℕ) (hq : 0 < q) (hT : finrank k T ≤ d*q)
    (w bin : ι → ℕ) (hw : ∑ b, w b ≤ d) (hb : ∀ b, 2^(bin b) ≤ 2*w b)
    (r : ℕ → ℕ → ℕ) (hr : ∀ i j, r i j ≤ size bin j)
    (f : ℕ → T →ₗ[k] W) (hf : ∀ i, F (2^i) ≤ LinearMap.ker (f i))
    (hdata : ∀ i j, j+3 ≤ i → 0 < r i j →
      ∃ (e : Fin (r i j) → T) (g u z : T),
        (∀ b, e b * e b = e b) ∧ (∀ b c, b ≠ c → e b * e c = 0) ∧
        (∀ t : T, ∃ v ∈ F (2*2^j), ∀ b, e b * v = e b * t) ∧
        g ∈ F (2*2^j) ∧ (∀ b, e b * g = e b * (x*z)) ∧
        (∃ v, (1 - ∑ b, e b) * (u*g - 1) = x*v) ∧
        ∀ b, 2^i+1 ≤ finrank k (LinearMap.range ((f i).comp (Algebra.lmul k T (e b)))))
    (N : ℕ) (hN : Nat.log 2 q < N) (P : ℕ) (hp : 0 < P) (hd : d ≤ 5*q)
    (hdim : finrank k M ≤ d)
    (hc : ∀ n : ℕ, 0 < n → n ≤ ⌈Real.sqrt d⌉₊ → (n : k) ≠ 0)
    (B : L →ₗ[k] End k M)
    (hcomm : ∀ u v, Commute (B u) (B v)) (hn : ∀ u, IsNilpotent (B u))
    (R : ℕ → Submodule k (Dual k L)) (hR : Antitone R) (hzero : finrank k (R 0) ≤ d)
    (hcovers : ∀ i ∈ range N, finrank k (R (i+1)) ≤ ∑ j ∈ range N, r i j)
    (hlarge : 560*(q : ℝ)*Real.sqrt q < (P:ℝ)+1) :
    let D := 2*⌈Real.sqrt d⌉₊+2
    ∃ H : ℕ → Submodule k L, Monotone H ∧
      (∀ j, (∀ u ∈ H j, ∀ χ ∈ R j, χ u = 0) ∧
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
  intro D
  have hw' := GrowthBudget.weighted F hm hmul x hx hs d q hq hT w bin hw hb r hr f hf hdata N
  obtain ⟨H,hmon,hcut,hbase,hsum⟩ := CutBudget.budget q d N hq hdim hN hc B hcomm hn
    R hR hzero (fun i j => (r i j : ℝ)) (by intros; positivity) hw'
    (fun i hi => by exact_mod_cast hcovers i hi)
  refine ⟨H,hmon,hcut,?_⟩
  intro s h e degree linear outside hcol hrow hcap ht hn' hout h0 h1
  by_contra! hshort
  have hbgt := Incidence.budget P q e degree linear hcol hrow
    (by simpa using ht) (by simpa using hn') D
  have hex := Incidence.excess P e degree h ht (by simpa using hshort)
  have hno := Slots.obstruction P q d D e (fun i => degree i - P)
    (fun j => finrank k L - finrank k (H (j+1))) _ hp hq hd (SlotScale.ceiling d)
    (fun i => by have := hcap i; omega) hex hbase hsum
    (hbgt 1 _ le_rfl _ (hout 0) h0)
    (fun j hj => hbgt (2*2^j+2) _ (by omega) _ (hout (j+1)) (h1 j hj))
  exact hlarge.not_ge hno

end RankCriteria.FilteredTransfer

end
