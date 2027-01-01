-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupLaw
public import RankCriteria.CupSpan
public import RankCriteria.CupComplement
public import RankCriteria.CupOverflow

@[expose] public section
noncomputable section

namespace RankCriteria.CupRigidity

open Module

open CupData Weight
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ}
variable [FiniteDimensional k V] {U : Type*} [AddCommGroup U] [Module k U]

/-- In the equality case the divisors of a single detected word give
a basis adapted to every filtration level. -/
theorem exact_filtration (v : Monomial m n → V) (mul : Monomial m n → End k V)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → mul x (v y) = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ t : k, t ≠ 0 ∧ mul x (v y) = t • v (joinWord x y))
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (P : ℕ) (hP : 0 < P) (a : Fin n → ℕ) (ha : ∀ i, a i ∈ Finset.Icc 1 P)
    (hsmall : ∀ i, a i < P → v (pureEven m i (a i + 1)) = 0)
    (F : ℕ → Submodule k V) (hF : Monotone F)
    (hunit : v (∅, 0) ∈ F 0)
    (ho : ∀ i, v ({i}, 0) ∈ F P)
    (he : ∀ i, v (pureEven m i 1) ∈ F (u P (a i)))
    (hm : ∀ (x : Monomial m n) (b d : ℕ), v x ∈ F b → ∀ w ∈ F d,
      mul x w ∈ F (b+d))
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
        (∀ i, 0 < x.2 i → v (pureEven m i (x.2 i+1)) = 0) ∧
        (∀ j, F j = Submodule.span k (v '' {z | z ∈ divisors x ∧ cost P a z ≤ j})) ∧
        ∃ t : Fin n → ℕ, x.1.card + ∑ i, t i = h ∧
          (∀ i, x.2 i + 1 = 2 ^ t i) ∧
          (∀ i, 0 < x.2 i →
            0 < t i ∧ a i = x.2 i ∧ 2 ^ t i < P + 1 ∧
            x.2 i * u P (a i) = P * t i ∧ (2 ^ t i - 1) ∣ P * t i)) := by
  have hm' := fun x y b d hx hy => hm x b d hx (v y) hy
  obtain ⟨hbound,heq⟩ := CupLaw.detected v mul hzero hprod hgen P hP a ha hsmall
    F hF hunit ho he hm' W hl hew hpow h hp T ht hlow
  refine ⟨hbound,fun hdim => ?_⟩
  obtain ⟨x,hx,hcost,hspan,hli,t,htot,hd,ht'⟩ := heq hdim
  have hmemb := CupFilter.filtered v mul hzero hprod P a F hunit ho he hm'
  have hz (i : Fin n) (hi : 0 < x.2 i) : v (pureEven m i (x.2 i+1)) = 0 := by
    obtain ⟨_,hai,hlt,_⟩ := ht' i hi
    rw [← hai]
    exact hsmall i (by have := hd i; omega)
  have hu (i : Fin n) (hi : 0 < x.2 i) : 0 < u P (a i) := by
    obtain ⟨hti,_,_,heq',_⟩ := ht' i hi
    have hpos : 0 < x.2 i * u P (a i) := heq'.symm ▸ Nat.mul_pos hP hti
    exact Nat.pos_of_ne_zero fun hzero' => by simp [hzero'] at hpos
  refine ⟨x,hx,hcost,hspan,hli,hz,?_,t,htot,hd,ht'⟩
  intro j
  refine CupSpan.recover (U := U) (divisors x) v (F j) (fun z => cost P a z ≤ j)
    hspan (fun i _ hi => hF hi (hmemb i)) ?_
  intro y hy hbad
  obtain ⟨c,_,hc,hjoin,hcst,hs⟩ := CupComplement.split P hP a x y hy hu
  refine ⟨T.comp (mul c), ?_, ?_, ?_⟩
  · intro w hw
    exact hlow (cost P a c + j) (by omega) (hm _ _ _ (hmemb c) w hw)
  · obtain ⟨r,hr,hr'⟩ := hprod c y hc
    rw [LinearMap.comp_apply,hr',hjoin,map_smul]
    exact smul_ne_zero hr hx
  · intro z hz' hne
    rw [LinearMap.comp_apply]
    by_cases hdis : Disjoint c.1 z.1
    · rcases hs z hz' hne hdis with hover|hlt
      · obtain ⟨r,_,hr⟩ := hprod c z hdis
        rw [hr,CupOverflow.truncate v mul hzero hprod x _ hz hover,smul_zero,map_zero]
      · exact hlow (cost P a c + cost P a z) (by omega) (hm _ _ _ (hmemb c) _ (hmemb z))
    · rw [hzero c z hdis,map_zero]

end RankCriteria.CupRigidity

end
