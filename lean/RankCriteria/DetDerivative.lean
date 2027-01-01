-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.DetDerivative

open Module

open MvPolynomial
variable {k ι : Type*} [Field k]

private def variation {n R : Type*} [DecidableEq n] [CommRing R]
    (s : Finset n) (f g : n → R) : R :=
  ∑ i ∈ s, ∏ j ∈ s, if j = i then g j else f j

private theorem variation_insert {n R : Type*} [DecidableEq n] [CommRing R]
    {a : n} {s : Finset n} (ha : a ∉ s) (f g : n → R) :
    variation (insert a s) f g =
      g a * (∏ j ∈ s, f j) + f a * variation s f g := by
  unfold variation
  rw [Finset.sum_insert ha, Finset.prod_insert ha, if_pos rfl, Finset.mul_sum]
  congr 1
  · apply congrArg (g a * ·)
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hja : j ≠ a := fun e => ha (e ▸ hj)
    rw [if_neg hja]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hai : a ≠ i := fun e => ha (e.symm ▸ hi)
    rw [Finset.prod_insert ha, if_neg hai]

private theorem deriv_prod_split {n : Type*} [DecidableEq n]
    (D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (s : Finset n) (f b e : n → MvPolynomial ι k)
    (h : ∀ i, D (f i) = b i + e i) :
    D (∏ i ∈ s, f i) = variation s f b + variation s f e := by
  induction s using Finset.induction_on with
  | empty =>
    simp [variation]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, h a,
      variation_insert ha f b, variation_insert ha f e]
    simp only [smul_eq_mul]
    ring

private theorem sum_update_perm {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M B : Matrix n n R) (ρ τ : Equiv.Perm n) (u : ℤˣ) :
    (∑ i, u • ∏ j, (M.updateRow i (B i)) (ρ j) (τ j)) =
      u • variation Finset.univ
        (fun j => M (ρ j) (τ j)) (fun j => B (ρ j) (τ j)) := by
  unfold variation
  rw [Finset.smul_sum]
  symm
  refine Fintype.sum_equiv ρ _ _ ?_
  intro i
  apply congrArg (fun x : R => u • x)
  refine Finset.prod_congr rfl ?_
  intro j _
  by_cases hji : j = i
  · subst j
    simp [Matrix.updateRow, Function.update]
  · have hρ : ρ j ≠ ρ i := fun h => hji (ρ.injective h)
    simp [Matrix.updateRow, Function.update, hji, hρ, Ne.symm hρ]

private theorem det_by_rows {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : Matrix n n R) :
    M.det = ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M i (σ i) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using
    Matrix.det_apply M.transpose

private theorem det_by_cols {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : Matrix n n R) :
    M.det = ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using
    det_by_rows M.transpose

theorem rows {n : Type*} [Fintype n] [DecidableEq n]
    (D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (M B E : Matrix n n (MvPolynomial ι k))
    (h : ∀ i j, D (M i j) = B i j + E i j) :
    D M.det = (∑ i, (M.updateRow i (B i)).det) +
      ∑ j, (M.transpose.updateRow j (E.transpose j)).det := by
  have hB :
      (∑ i, (M.updateRow i (B i)).det) =
        ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
          variation Finset.univ (fun i => M i (σ i)) (fun i => B i (σ i)) := by
    simp only [det_by_rows]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro σ _
    exact sum_update_perm M B (Equiv.refl n) σ (Equiv.Perm.sign σ)
  have hE :
      (∑ j, (M.transpose.updateRow j (E.transpose j)).det) =
        ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
          variation Finset.univ (fun i => M i (σ i)) (fun i => E i (σ i)) := by
    simp only [det_by_cols]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro σ _
    exact sum_update_perm M.transpose E.transpose σ (Equiv.refl n)
      (Equiv.Perm.sign σ)
  change D.toLinearMap M.det = _
  rw [hB, hE, det_by_rows M, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hd := deriv_prod_split D Finset.univ
    (fun i => M i (σ i)) (fun i => B i (σ i)) (fun i => E i (σ i))
    (fun i => h i (σ i))
  rw [← smul_add, ← hd]
  simp only [Units.smul_def, map_zsmul] <;> rfl

end RankCriteria.DetDerivative

end
