-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupRigidity
public import RankCriteria.CupAction
public import RankCriteria.CupTable

@[expose] public section
noncomputable section

namespace RankCriteria.CupPresentation

open Module

open CupData CupTable Weight
variable {k V U : Type*} [Field k] [Ring V] [Algebra k V] [FiniteDimensional k V]
    [AddCommGroup U] [Module k U] {m n : ℕ}

/-- The equality case as a full table of products of basis vectors and a
basis for every filtration level, including the single-witness case. -/
theorem equality_case (v : Monomial m n → V) (hv : v (∅, 0) = 1)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → v x * v y = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 →
      v x * v y = ((-1 : k)^crossings x.1 y.1) • v (joinWord x y))
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (P : ℕ) (hP : 0 < P) (a : Fin n → ℕ) (ha : ∀ i, a i ∈ Finset.Icc 1 P)
    (hsmall : ∀ i, a i < P → v (pureEven m i (a i + 1)) = 0)
    (F : ℕ → Submodule k V) (hF : Monotone F)
    (hunit : (1 : V) ∈ F 0)
    (ho : ∀ i, v ({i}, 0) ∈ F P)
    (he : ∀ i, v (pureEven m i 1) ∈ F (u P (a i)))
    (hm : ∀ (x : Monomial m n) (b d : ℕ), v x ∈ F b → ∀ w ∈ F d,
      v x * w ∈ F (b+d))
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
        (∀ y ∈ divisors x, ∀ z ∈ divisors x,
          v y * v z = if Disjoint y.1 z.1 ∧ joinWord y z ∈ divisors x
            then ((-1 : k)^crossings y.1 z.1) • v (joinWord y z) else 0) ∧
        (∀ j, F j = Submodule.span k (v '' {z | z ∈ divisors x ∧ cost P a z ≤ j})) ∧
        ((∀ i, a i = P) → x.2 = 0 ∧ x.1.card = h ∧
          F (P-1) ≤ Submodule.span k ({1} : Set V) ∧
          ∀ (σ : V →ₐ[k] V) (O : Submodule k V), Disjoint O (Submodule.span k ({1} : Set V)) →
            (∀ i, σ (v ({i},0)) - v ({i},0) ∈ O) →
            (∀ z ∈ F P, σ z - z ∈ F (P-1)) →
            ∀ z, σ z = z) ∧
        ∃ t : Fin n → ℕ, x.1.card + ∑ i, t i = h ∧
          (∀ i, x.2 i + 1 = 2 ^ t i) ∧
          (∀ i, 0 < x.2 i →
            0 < t i ∧ a i = x.2 i ∧ 2 ^ t i < P + 1 ∧
            x.2 i * u P (a i) = P * t i ∧ (2 ^ t i - 1) ∣ P * t i)) := by
  let μ : Monomial m n → End k V := fun x => Algebra.lmul k V (v x)
  have hμ : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ c : k, c ≠ 0 ∧
      v x * v y = c • v (joinWord x y) := by
    intro x y hxy
    exact ⟨_,pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero),hprod _ _ hxy⟩
  obtain ⟨hbound,heq⟩ := CupRigidity.exact_filtration v μ hzero hμ hgen P hP a ha hsmall
    F hF (by rw [hv]; exact hunit) ho he hm W hl hew hpow h hp T ht hlow
  refine ⟨hbound,fun hdim => ?_⟩
  obtain ⟨x,hx,hcost,hspan,hli,hz,hj,t,htot,hd,ht'⟩ := heq hdim
  refine ⟨x,hx,hcost,hspan,hli,hz,fun y hy z hz' =>
    CupTable.product v hzero hprod x hz y z hy hz',hj,?_,t,htot,hd,ht'⟩
  intro hall
  have hempty : x.2 = 0 := by
    funext i
    change x.2 i = 0
    by_contra hne
    obtain ⟨_,hai,hlti,_⟩ := ht' i (Nat.pos_of_ne_zero hne)
    have := hd i
    rw [hall i] at hai
    omega
  have hcard : x.1.card = h := by
    simp [cost,hempty] at hcost
    exact hcost.resolve_right hP.ne'
  exact ⟨hempty,hcard,CupAction.fixed v hv hμ x hempty hspan P hP a F ho hj⟩

end RankCriteria.CupPresentation

end
