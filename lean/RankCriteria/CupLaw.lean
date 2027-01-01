-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupFilter
public import RankCriteria.CupBasis
public import RankCriteria.CupOrder
public import RankCriteria.CupDown
public import RankCriteria.CupCap

@[expose] public section
noncomputable section

namespace RankCriteria.CupLaw

open Module

open CupData Weight
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ}
variable [FiniteDimensional k V] {U : Type*} [AddCommGroup U] [Module k U]

/-- A monomial basis for a multiplicative filtration with even powers
preserving the last allowance. The selected family is divisor closed. -/
theorem filtration (v : Monomial m n → V) (mul : Monomial m n → End k V)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → mul x (v y) = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ t : k, t ≠ 0 ∧ mul x (v y) = t • v (joinWord x y))
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (P : ℕ) (hP : 0 < P) (a : Fin n → ℕ) (ha : ∀ i, a i ∈ Finset.Icc 1 P)
    (hsmall : ∀ i, a i < P → v (pureEven m i (a i + 1)) = 0)
    (F : ℕ → Submodule k V) (hF : Monotone F)
    (hunit : v (∅, 0) ∈ F 0)
    (ho : ∀ i, v ({i}, 0) ∈ F P)
    (he : ∀ i, v (pureEven m i 1) ∈ F (u P (a i)))
    (hm : ∀ (x y : Monomial m n) (b d : ℕ), v x ∈ F b → v y ∈ F d →
      mul x (v y) ∈ F (b+d))
    (W : Submodule k V)
    (hl : W ⊓ F (u P P) ≤ Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)))
    (hew : ∀ i, v (pureEven m i (P+1)) ∈ W)
    (hpow : ∀ i, a i = P → v (pureEven m i (P+1)) ∈ F (u P P)) :
    F ⌊(P : ℝ) * Real.logb 2 (finrank k V : ℝ)⌋₊ = ⊤ ∧
    ∃ B : Finset (Monomial m n),
      B.card = finrank k V ∧
      Submodule.span k (v '' (B : Set (Monomial m n))) = ⊤ ∧
      LinearIndependent k (fun x : ↥B => v x.val) ∧
      ∀ x ∈ B, divisors x ⊆ B ∧ (∀ i, x.2 i ≤ a i) ∧
        v x ∈ F (cost P a x) ∧ cost P a x ≤ ⌊(P : ℝ) * Real.logb 2 (finrank k V : ℝ)⌋₊ := by
  have hp : ∀ i, v (pureEven m i (a i + 1)) ∈
      Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)) := by
    intro i
    rcases (Finset.mem_Icc.mp (ha i)).2.lt_or_eq with hi | hi
    · rw [hsmall i hi]
      exact Submodule.zero_mem _
    · rw [hi]
      exact hl ⟨hew i,hpow i hi⟩
  obtain ⟨c,hc,hs,hi⟩ := CupOrder.choose m n a (fun i => (Finset.mem_Icc.mp (ha i)).1)
  have cap := CupCap.capped v mul hzero hprod c hc a hs hp
  obtain ⟨B,hB,hspan,hcard,hli⟩ := CupBasis.basis v c a hgen hi cap
  have hmem (x : Monomial m n) (hx : x ∈ B) :
      divisors x ⊆ B ∧ (∀ i, x.2 i ≤ a i) ∧
        v x ∈ F (cost P a x) ∧ cost P a x ≤ ⌊(P : ℝ) * Real.logb 2 (finrank k V : ℝ)⌋₊ := by
    have hr := (hB x).mp hx
    have hd : divisors x ⊆ B := fun y hy =>
      (hB y).mpr (CupDown.closed v mul hzero hprod c hc x hr y hy)
    refine ⟨hd,cap x hr,CupFilter.filtered v mul hzero hprod P a F hunit ho he hm x,?_⟩
    rw [← hcard]
    exact (cost_bound P hP a x B ha (cap x hr) hd).1
  refine ⟨top_unique ?_, B,hcard,hspan,hli,hmem⟩
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨_,_,hv,hc'⟩ := hmem x hx
  exact hF hc' hv

/-- The dimension estimate and the restrictions at equality for a
nonzero transfer vanishing on all weights below hP. -/
theorem detected (v : Monomial m n → V) (mul : Monomial m n → End k V)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → mul x (v y) = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ t : k, t ≠ 0 ∧ mul x (v y) = t • v (joinWord x y))
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (P : ℕ) (hP : 0 < P) (a : Fin n → ℕ) (ha : ∀ i, a i ∈ Finset.Icc 1 P)
    (hsmall : ∀ i, a i < P → v (pureEven m i (a i + 1)) = 0)
    (F : ℕ → Submodule k V) (hF : Monotone F)
    (hunit : v (∅, 0) ∈ F 0)
    (ho : ∀ i, v ({i}, 0) ∈ F P)
    (he : ∀ i, v (pureEven m i 1) ∈ F (u P (a i)))
    (hm : ∀ (x y : Monomial m n) (b d : ℕ), v x ∈ F b → v y ∈ F d →
      mul x (v y) ∈ F (b+d))
    (W : Submodule k V)
    (hl : W ⊓ F (u P P) ≤ Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)))
    (hew : ∀ i, v (pureEven m i (P+1)) ∈ W)
    (hpow : ∀ i, a i = P → v (pureEven m i (P+1)) ∈ F (u P P))
    (h : ℕ) (hp : Odd (P+1))
    (T : V →ₗ[k] U) (ht : T ≠ 0)
    (hlow : ∀ j < h*P, F j ≤ LinearMap.ker T) :
    2^h ≤ finrank k V ∧
    (finrank k V = 2^h →
      ∃ x : Monomial m n, T (v x) ≠ 0 ∧ cost P a x = h * P ∧
        Submodule.span k (v '' (divisors x : Set (Monomial m n))) = ⊤ ∧
        LinearIndependent k (fun z : ↥(divisors x) => v z.val) ∧
        ∃ t : Fin n → ℕ, x.1.card + ∑ i, t i = h ∧
          (∀ i, x.2 i + 1 = 2 ^ t i) ∧
          (∀ i, 0 < x.2 i →
            0 < t i ∧ a i = x.2 i ∧ 2 ^ t i < P + 1 ∧
            x.2 i * u P (a i) = P * t i ∧ (2 ^ t i - 1) ∣ P * t i)) := by
  obtain ⟨_,B,hcard,hspan,hli,hB⟩ := filtration v mul hzero hprod hgen P hP a ha hsmall
    F hF hunit ho he hm W hl hew hpow
  have hit : ∃ x ∈ B, T (v x) ≠ 0 := by
    by_contra! hn
    have hsub : Submodule.span k (v '' (B : Set (Monomial m n))) ≤ LinearMap.ker T := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      exact LinearMap.mem_ker.mpr (hn x hx)
    rw [hspan] at hsub
    exact ht (LinearMap.ker_eq_top.mp (top_unique hsub))
  obtain ⟨x,hx,hne⟩ := hit
  obtain ⟨hd,hcap,hcost,_⟩ := hB x hx
  have hlo : h*P ≤ cost P a x := by
    exact le_of_not_gt fun hlt => hne (LinearMap.mem_ker.mp (hlow _ hlt hcost))
  refine ⟨((cost_bound P hP a x B ha hcap hd).2.2 h hlo).trans hcard.le, ?_⟩
  intro heq
  obtain ⟨rfl',hc,t⟩ := cost_equality P h hP hp a x B ha hcap hd (hcard.trans heq) hlo
  subst B
  exact ⟨x,hne,hc,hspan,hli,t⟩

end RankCriteria.CupLaw

end
