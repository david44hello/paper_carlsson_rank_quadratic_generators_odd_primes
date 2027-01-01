-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.MinorEntry

open Module

open MvPolynomial Matrix
variable {k ι m n : Type*} [Field k] [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]

private lemma pencil_mul {p : Type*} (Z : ι → Matrix m n k) (u : ι → k)
    (B : Matrix n p k) :
    pencil Z u * B = pencil (fun j => Z j * B) u := by
  ext a b
  simp only [pencil, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma mul_pencil {p : Type*} (B : Matrix p m k) (Z : ι → Matrix m n k)
    (u : ι → k) :
    B * pencil Z u = pencil (fun j => B * Z j) u := by
  ext a b
  simp only [pencil, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  exact mul_left_comm _ _ _

private lemma weighted_identity [DecidableEq ι] (Z : ι → Matrix m n k)
    (i : ι) (P : Matrix n m k)
    (h : ∀ j l : ι, Z j * P * Z l - Z l * P * Z j =
      (if l = i then Z j else 0) - (if j = i then Z l else 0))
    (u : ι → k) (l : ι) :
    pencil Z u * P * Z l + Z l * (u i • (1 : Matrix n n k) - P * pencil Z u) =
      (if l = i then pencil Z u else 0) := by
  have hi (j : ι) :
      u j • (if j = i then Z l else 0) =
        (if j = i then u j • Z l else 0) := by
    by_cases hj : j = i <;> simp [hj]
  have hs :
      pencil Z u * P * Z l - Z l * P * pencil Z u =
        (if l = i then pencil Z u else 0) - u i • Z l := by
    rw [pencil_mul, pencil_mul, mul_pencil]
    unfold pencil
    rw [← Finset.sum_sub_distrib]
    simp only [← smul_sub, h]
    simp only [smul_sub, hi, Finset.sum_sub_distrib]
    by_cases hl : l = i <;> simp [hl]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc]
  calc
    _ = (pencil Z u * P * Z l - Z l * P * pencil Z u) + u i • Z l := by
      abel
    _ = _ := by rw [hs, sub_add_cancel]

private lemma derivative_entry [DecidableEq ι] (Z : ι → Matrix m n k)
    (u : ι → k) (a : m) (b : n) :
    mkDerivation k (fun j => C (σ := ι) (u j)) (polynomial Z a b) =
      C (pencil Z u a b) := by
  let D := mkDerivation k (fun j => C (σ := ι) (u j))
  have hX (j : ι) : D (X j) = C (u j) := by
    simp only [D, mkDerivation_X]
  have hC (c : k) : D (C c) = 0 := by
    change D (algebraMap k (MvPolynomial ι k) c) = 0
    exact D.map_algebraMap c
  change D (polynomial Z a b) = C (pencil Z u a b)
  simp only [polynomial, Matrix.of_apply, pencil, Matrix.sum_apply,
    Matrix.smul_apply, map_sum, Derivation.leibniz, hX, hC,
    smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero, map_mul, mul_comm]

private lemma expand_left (Z : ι → Matrix m n k) (L : Matrix m m k)
    (a : m) (b : n) :
    (∑ x, C (L a x) * polynomial Z x b) =
      ∑ l, X l * C ((L * Z l) a b) := by
  simp only [polynomial, Matrix.of_apply, Matrix.mul_apply,
    map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma expand_right (Z : ι → Matrix m n k) (R : Matrix n n k)
    (a : m) (b : n) :
    (∑ y, C (R y b) * polynomial Z a y) =
      ∑ l, X l * C ((Z l * R) a b) := by
  simp only [polynomial, Matrix.of_apply, Matrix.mul_apply,
    map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem identity [DecidableEq ι] (Z : ι → Matrix m n k) (i : ι) (P : Matrix n m k)
    (h : ∀ j l : ι, Z j * P * Z l - Z l * P * Z j =
      (if l = i then Z j else 0) - (if j = i then Z l else 0))
    (u : ι → k) :
    let D := mkDerivation k (fun j => C (σ := ι) (u j))
    let A := polynomial Z
    let M := pencil Z u
    (∀ a b, D (A a b) = C (M a b)) ∧
    ∀ a b, X i * D (A a b) =
      (∑ x, C ((M*P) a x) * A x b) +
      ∑ y, C ((u i • (1 : Matrix n n k) - P*M) y b) * A a y := by
  dsimp only
  refine ⟨derivative_entry Z u, fun a b => ?_⟩
  rw [derivative_entry Z u, expand_left, expand_right, ← Finset.sum_add_distrib]
  symm
  calc
    _ = ∑ l : ι, if l = i then X l * C (pencil Z u a b) else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_add, ← map_add, ← Matrix.add_apply, weighted_identity Z i P h u l]
      by_cases hl : l = i <;> simp [hl]
    _ = _ := by simp

end RankCriteria.MinorEntry

end
