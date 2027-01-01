-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.NilCoeff

open Module

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
open Polynomial

/-- Vanishing on a cofinite set of scalar arguments forces every coefficient
to vanish, including when the coefficient algebra has zero divisors. -/
theorem vanish [Infinite k] (P : Polynomial A) (s : Set k) (hs : s.Finite)
    (h : ∀ t ∉ s, P.eval (algebraMap k A t) = 0) : P = 0 := by
  classical
  suffices aux : ∀ (d : ℕ) (Q : Polynomial A) (T : Set k), T.Finite →
      Q.natDegree < d →
      (∀ t ∉ T, Q.eval (algebraMap k A t) = 0) → Q = 0 by
    exact aux (P.natDegree + 1) P s hs (Nat.lt_succ_self _) h
  intro d
  induction d with
  | zero =>
    intro Q T hT hd hv
    omega
  | succ d ih =>
    intro Q T hT hd hv
    have hex : ∃ a : k, a ∉ T := by
      by_contra! hall
      exact Set.infinite_univ (hT.subset (fun t _ => hall t))
    obtain ⟨a, ha⟩ := hex
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr
      (show Q.IsRoot (algebraMap k A a) from hv a ha)
    by_cases hR0 : R = 0
    · simp [hR, hR0]
    have hdeg : R.natDegree < d := by
      by_contra! hge
      have hcoef : Q.coeff (R.natDegree + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have htop : R.coeff (R.natDegree + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
      rw [hR, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, htop,
        mul_zero, sub_zero] at hcoef
      apply hR0
      apply leadingCoeff_eq_zero.mp
      exact hcoef
    have hz : R = 0 := by
      apply ih R (insert a T) (hT.insert a) hdeg
      intro t ht
      have hta : t ≠ a := by
        intro he
        exact ht (by simp [he])
      have htT : t ∉ T := by
        intro hm
        exact ht (by simp [hm])
      have heval : (t - a) • R.eval (algebraMap k A t) = 0 := by
        rw [Algebra.smul_def, map_sub]
        simpa only [hR, eval_mul, eval_sub, eval_X, eval_C] using hv t htT
      exact (smul_eq_zero.mp heval).resolve_left (sub_ne_zero.mpr hta)
    simp [hR, hz]

private lemma eval_finset_product {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial A) (a : A) :
    (∏ i ∈ S, P i).eval a = ∏ i ∈ S, (P i).eval a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi, eval_mul, ih]

private lemma eval_derivative_affine_pow (x y : A) (n : ℕ) :
    (derivative ((C x + X * C y) ^ n)).eval 0 =
      (n : A) * x ^ (n - 1) * y := by
  have h0 : (C x + X * C y).eval 0 = x := by
    simp
  have h1 : (derivative (C x + X * C y)).eval 0 = y := by
    simp [derivative_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivative_mul, eval_add, eval_mul, eval_mul,
      eval_pow, h0, h1, ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

private lemma eval_derivative_product_zero {ι : Type*} [DecidableEq ι]
    (P : ι → Polynomial A) (S : Finset ι) (b : A)
    (h : ∀ i ∈ S, b * (∏ j ∈ S.erase i, (P j).eval 0) = 0) :
    b * (derivative (∏ i ∈ S, P i)).eval 0 = 0 := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i S hi ih =>
    have hi0 := h i (Finset.mem_insert_self i S)
    rw [Finset.erase_insert hi] at hi0
    have hrec :
        b * (P i).eval 0 * (derivative (∏ j ∈ S, P j)).eval 0 = 0 := by
      apply ih
      intro j hj
      have hji : j ≠ i := by
        intro he
        subst j
        exact hi hj
      have herase : (insert i S).erase j = insert i (S.erase j) := by
        ext l
        by_cases hl : l = i
        · subst l
          simp [Ne.symm hji]
        · simp [hl]
      have hni : i ∉ S.erase j := by
        simp [hi]
      have hj0 := h j (by simp [hj])
      rw [herase, Finset.prod_insert hni, ← mul_assoc] at hj0
      exact hj0
    rw [Finset.prod_insert hi, derivative_mul, eval_add, eval_mul,
      eval_mul, eval_finset_product]
    linear_combination (derivative (P i)).eval 0 * hi0 + hrec

/-- Multiply the linear coefficient by one more kernel factor to
cancel every term with a differentiated section. -/
theorem first_order [Infinite k] (x y w u : A) (n : ℕ) (hn : 0 < n)
    (hc : (n : k) ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Polynomial A) (s : Set k) (hs : s.Finite)
    (hh : ∀ t ∉ s, (x + t • y)^n * (∏ i, (P i).eval (algebraMap k A t)) * w = 0)
    (hder : ∀ i, x^n * u * (∏ j ∈ Finset.univ.erase i, (P j).coeff 0) * w = 0) :
    x^(n-1) * u * (∏ i, (P i).coeff 0) * (y * w) = 0 := by
  simp only [coeff_zero_eq_eval_zero] at hder ⊢
  have hpoly :
      (C x + X * C y)^n * (∏ i, P i) * C w = 0 := by
    apply vanish _ s hs
    intro t ht
    simpa only [eval_mul, eval_pow, eval_add, eval_C, eval_X,
      eval_finset_product, Algebra.smul_def] using hh t ht
  have hprod :
      x^n * u * w * (derivative (∏ i, P i)).eval 0 = 0 := by
    apply eval_derivative_product_zero
    intro i _
    linear_combination (hder i)
  have hd :
      (derivative ((C x + X * C y)^n * (∏ i, P i) * C w)).eval 0 = 0 := by
    rw [hpoly]
    simp
  simp only [derivative_mul, derivative_C, mul_zero, zero_mul,
    add_zero, zero_add, eval_mul, eval_add, eval_C, eval_X, eval_pow,
    eval_finset_product, eval_derivative_affine_pow] at hd
  have hz :
      (n : k) • (x^(n-1) * u * (∏ i, (P i).eval 0) * (y * w)) = 0 := by
    rw [Algebra.smul_def, map_natCast]
    linear_combination u * hd - hprod
  exact (smul_eq_zero.mp hz).resolve_left hc

end RankCriteria.NilCoeff

end
