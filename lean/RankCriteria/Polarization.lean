-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Polarization

open Module

variable {k D T : Type*} [Field k] [Infinite k]
    [AddCommGroup D] [Module k D] [AddCommGroup T] [Module k T]

private lemma scalar_coeff_one_zero (n : ℕ) (c : ℕ → k)
    (h : ∀ z : k, ∑ i ∈ Finset.range (n + 2), z ^ i * c i = 0) :
    c 1 = 0 := by
  classical
  let P (s : Finset ℕ) : Polynomial k :=
    ∑ i ∈ s, Polynomial.monomial i (c i)
  have evalP (s : Finset ℕ) (z : k) :
      (P s).eval z = ∑ i ∈ s, z ^ i * c i := by
    unfold P
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Polynomial.eval_add,
        Polynomial.eval_monomial, ih, mul_comm]
  have coeffP (s : Finset ℕ) :
      (P s).coeff 1 = ∑ i ∈ s, if i = 1 then c i else 0 := by
    unfold P
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.coeff_add, ih]
      by_cases hi' : i = 1
      · subst i
        simp [Polynomial.coeff_monomial]
      · simp [Polynomial.coeff_monomial, hi', Ne.symm hi']
  have hp : P (Finset.range (n + 2)) = 0 := by
    apply Polynomial.funext
    intro z
    rw [evalP, h z, Polynomial.eval_zero]
  have hmem : 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  have hh := coeffP (Finset.range (n + 2))
  rw [hp, Polynomial.coeff_zero, Finset.sum_eq_single_of_mem 1 hmem] at hh
  · simpa using hh.symm
  · intro i _ hi
    simp [hi]

private lemma vector_coeff_one_zero (n : ℕ) (f : ℕ → T)
    (h : ∀ z : k, ∑ i ∈ Finset.range (n + 2), z ^ i • f i = 0) :
    f 1 = 0 := by
  have hφ (φ : T →ₗ[k] k) : φ (f 1) = 0 := by
    apply scalar_coeff_one_zero n (fun i => φ (f i))
    intro z
    have hz := congrArg φ (h z)
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using hz
  let B := Module.Free.chooseBasis k T
  apply B.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  exact hφ (B.coord i)

private lemma polarize_step (p n : ℕ) [Fact p.Prime] [CharP k p]
    (hn : n + 1 < p) (X : D →ₗ[k] End k T)
    (hc : ∀ a b, Commute (X a) (X b))
    (t : T) (h : ∀ a, (X a ^ (n + 1)) t = 0) (a b : D) :
    (X a ^ n) (X b t) = 0 := by
  let ev : End k T →ₗ[k] T :=
    { toFun := fun u => u t
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let F (i : ℕ) : End k T :=
    X b ^ i * X a ^ (n + 1 - i) * ((n + 1).choose i : End k T)
  have hsum (z : k) :
      ∑ i ∈ Finset.range (n + 2), z ^ i • ev (F i) = 0 := by
    have hcomm : Commute (z • X b) (X a) := by
      change (z • X b) * X a = X a * (z • X b)
      rw [smul_mul_assoc, mul_smul_comm, (hc b a).eq]
    have hz : ev (X (z • b + a) ^ (n + 1)) = 0 := h _
    rw [map_add, map_smul, hcomm.add_pow, map_sum] at hz
    simpa only [F, smul_pow, smul_mul_assoc, map_smul] using hz
  have hv : ev (F 1) = 0 :=
    vector_coeff_one_zero (k := k) n (fun i => ev (F i)) hsum
  have eval_mul_nat (u : End k T) (m : ℕ) :
      ev (u * (m : End k T)) = (m : k) • ev u := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.cast_succ, mul_add, mul_one, map_add, ih,
        add_smul, one_smul]
  have hchoose : (n + 1).choose 1 = n + 1 := by simp
  unfold F at hv
  rw [pow_one, Nat.add_sub_cancel, hchoose, eval_mul_nat,
    ((hc b a).pow_right n).eq] at hv
  have hne : ((n + 1 : ℕ) : k) ≠ 0 := by
    intro hz
    have hdvd : p ∣ n + 1 := (CharP.cast_eq_zero_iff k p (n + 1)).mp hz
    exact (Nat.not_le_of_gt hn) (Nat.le_of_dvd (Nat.succ_pos n) hdvd)
  have ht : ev (X a ^ n * X b) = 0 := (smul_eq_zero.mp hv).resolve_left hne
  exact ht

/-- If the diagonal vanishes, a symmetric product of fewer factors
than the characteristic vanishes on all inputs. -/
theorem polarize (p q : ℕ) [Fact p.Prime] [CharP k p] (hq : q < p)
    (X : D →ₗ[k] End k T) (hc : ∀ a b, Commute (X a) (X b))
    (t : T) (h : ∀ a, (X a ^ q) t = 0) (l : List D) (hl : l.length = q) :
    (l.map X).prod t = 0 := by
  induction q generalizing t l with
  | zero =>
    have ht : t = 0 := by simpa using h 0
    rw [ht, map_zero]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      have hl' : l.length = n := by simpa using hl
      have ht : ∀ a, (X a ^ n) (X b t) = 0 :=
        fun a => polarize_step p n hq X hc t h a b
      have hcomm (m : List D) : Commute (X b) (m.map X).prod := by
        induction m with
        | nil => simp [Commute, SemiconjBy]
        | cons d m ihm =>
          rw [List.map_cons, List.prod_cons]
          exact (hc b d).mul_right ihm
      rw [List.map_cons, List.prod_cons, (hcomm l).eq, Module.End.mul_apply]
      exact ih (by omega) (X b t) ht l hl'

end RankCriteria.Polarization

end
