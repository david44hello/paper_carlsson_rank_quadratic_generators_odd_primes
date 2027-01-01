-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.NilRankSelect
public import RankCriteria.NilDelta
public import RankCriteria.NilDerivative
public import RankCriteria.NilProducts
public import RankCriteria.NilAmbient

@[expose] public section
noncomputable section

namespace RankCriteria.Nilpotent

open Module

open NilRankSelect NilDerivative

variable {k A T : Type*} [Field k] [Infinite k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private theorem orbit_mono (ρ : A →ₐ[k] End k T) (v : T) (x : A)
    (i j : ℕ) (h : i ≤ j) (a : A) (ha : evaluate ρ v (x^i * a) = 0) :
    evaluate ρ v (x^j * a) = 0 := by
  change ρ (x^i * a) v = 0 at ha
  change ρ (x^j * a) v = 0
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, map_mul, Module.End.mul_apply, ha, map_zero]

private theorem mul_pow (x : A) (j : ℕ) (a : A) :
    ((LinearMap.mul k A x : End k A) ^ j) a = x^j * a := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc]; rfl

/-- A subspace of small codimension cutting all long products in a
nil ideal of a faithfully represented commutative algebra. -/
theorem algebra_cut (b : ℕ) (hc : ∀ n : ℕ, 0 < n → n ≤ b → (n : k) ≠ 0)
    (ρ : A →ₐ[k] End k T) (hρ : Function.Injective ρ)
    (I : Ideal A) (hn : ∀ x ∈ I, IsNilpotent x) :
    ∃ U : Submodule k A, (b+1) * finrank k (A ⧸ U) ≤ finrank k T ∧
      ∀ z : Fin (2*b+2) → A, (∀ i, z i ∈ I) → (∀ i, z i ∈ U) → (∏ i, z i) = 0 := by
  obtain ⟨x,v,M,hx,hM,hglobal,horbit⟩ := NilRankSelect.choose ρ hρ I hn b
  let f := evaluate ρ v
  let U := Submodule.span k {z | ∃ j < M, ∃ a : A,
      f (x^((b+1)*j+b) * a) = 0 ∧ z = x^j * a}
  have hmono := orbit_mono ρ v x
  refine ⟨U, ?_, ?_⟩
  · let L : End k A := LinearMap.mul k A x
    have hpow (i : ℕ) (a : A) : (L ^ i) a = x^i * a := mul_pow x i a
    have hnil : L ^ M = 0 := by ext a; rw [hpow, hM, zero_mul]; rfl
    refine le_trans (NilDelta.bound L M b hnil f U ?_ ?_)
      (Submodule.finrank_le (LinearMap.range f))
    · intro j hj a ha
      rw [hpow] at ha ⊢
      exact Submodule.subset_span ⟨j, hj, a, ha, rfl⟩
    · intro i j hij a ha
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hpow] at ha ⊢
      exact hmono i j hij a ha
  · have hmax : Maximal f I b x := fun y hy => hglobal y hy v
    have hbase : ∀ y ∈ I, Maximal f I b y →
        ∀ a c, f (y^b * a) = 0 → f (y^b * c) = 0 → y^b * a * c = 0 := by
      intro y hy hm a c ha hc'
      exact NilChoice.lift_zero ρ hρ y b v (family ρ y b) (fun _ _ => rfl)
        (fun w => (hglobal y hy w).trans (hm x hx)) a c ha hc'
    apply NilProducts.products f I x b M hx hmono
    · intro j hj a c ha hc'
      exact NilChoice.lift_zero ρ hρ x _ v (family ρ x ((b+1)*j+b)) (fun _ _ => rfl)
        (horbit j hj) a c ha hc'
    · intro a ha w hw
      simpa using NilDerivative.descend f I b hc hbase b le_rfl x hx hmax a ha w hw

/-- Theorem 3.1. A space of commuting nilpotent operators over an infinite
field admits the indicated cut if all integers from 1 through b survive
in the field. -/
theorem commuting_cut (b : ℕ) (hc : ∀ n : ℕ, 0 < n → n ≤ b → (n : k) ≠ 0)
    (N : Submodule k (End k T))
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, Commute x y) (hn : ∀ x ∈ N, IsNilpotent x) :
    ∃ H : Submodule k (End k T), H ≤ N ∧
      finrank k N ≤ finrank k H + finrank k T / (b+1) ∧
      ∀ l : List (End k T), l.length = 2*b+2 → (∀ x ∈ l, x ∈ H) → l.prod = 0 := by
  apply NilAmbient.reduce b N hcomm hn
  intro B _ _ _ ρ hρ I hi
  exact algebra_cut b hc ρ hρ I hi

end RankCriteria.Nilpotent

end
