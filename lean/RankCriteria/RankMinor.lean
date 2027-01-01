-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.RankMinor

open Module
open scoped Matrix

variable {k m n : Type*} [Field k] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private def colSpan (M : Matrix m n k) : Submodule k (m → k) :=
  Submodule.span k (Set.range (fun j i => M i j))

private lemma rank_colSpan (M : Matrix m n k) :
    M.rank = finrank k (colSpan M) := by
  exact Matrix.rank_eq_finrank_span_cols M

private lemma choose_columns (M : Matrix m n k) (r : ℕ) (h : r ≤ M.rank) :
    ∃ b : Fin r → n, r ≤ (M.submatrix id b).rank := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih (Nat.le_of_succ_le h)
    have hsmall : (M.submatrix id b).rank ≤ r := by
      simpa using (M.submatrix id b).rank_le_card_width
    rw [rank_colSpan] at h hb hsmall
    have hex : ∃ j : n, (fun i => M i j) ∉ colSpan (M.submatrix id b) := by
      by_contra! hall
      have hle : colSpan M ≤ colSpan (M.submatrix id b) := by
        unfold colSpan
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact hall j
      exact (Nat.not_succ_le_self r)
        (h.trans ((Submodule.finrank_mono hle).trans hsmall))
    obtain ⟨j, hj⟩ := hex
    let c : Fin (r + 1) → n := Fin.cons j b
    have hlt : colSpan (M.submatrix id b) < colSpan (M.submatrix id c) := by
      apply lt_of_le_not_ge
      · unfold colSpan
        apply Submodule.span_le.mpr
        rintro _ ⟨t, rfl⟩
        apply Submodule.subset_span
        refine ⟨t.succ, ?_⟩
        change (fun i => M i (c t.succ)) = (fun i => M i (b t))
        simp [c]
      · intro hle
        apply hj
        apply hle
        unfold colSpan
        apply Submodule.subset_span
        refine ⟨0, ?_⟩
        change (fun i => M i (c 0)) = (fun i => M i j)
        simp [c]
    refine ⟨c, ?_⟩
    rw [rank_colSpan]
    exact Nat.succ_le_of_lt
      (lt_of_le_of_lt hb (Submodule.finrank_lt_finrank_of_lt hlt))

private lemma colSpan_eq_range (A : Matrix n n k) :
    colSpan A = LinearMap.range A.mulVecLin := by
  apply le_antisymm
  · unfold colSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨fun t => (1 : Matrix n n k) t j, ?_⟩
    funext i
    change (A * (1 : Matrix n n k)) i j = A i j
    rw [mul_one]
  · rintro _ ⟨x, rfl⟩
    have heq : A.mulVecLin x = ∑ j : n, x j • (fun i : n => A i j) := by
      funext i
      rw [Finset.sum_apply]
      change (∑ j : n, A i j * x j) = ∑ j : n, x j * A i j
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [heq]
    apply Submodule.sum_mem
    intro j _
    apply (colSpan A).smul_mem
    unfold colSpan
    apply Submodule.subset_span
    exact ⟨j, rfl⟩

private lemma full_rank_iff_det_ne_zero (A : Matrix n n k) :
    Fintype.card n ≤ A.rank ↔ A.det ≠ 0 := by
  have hsurj : Fintype.card n ≤ A.rank ↔ Function.Surjective A.mulVecLin := by
    rw [rank_colSpan, colSpan_eq_range, ← LinearMap.range_eq_top]
    constructor
    · intro h
      by_contra hne
      have hlt : LinearMap.range A.mulVecLin < ⊤ :=
        lt_of_le_of_ne le_top hne
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      exact (not_lt_of_ge h) (by simpa using hdim)
    · intro h
      rw [h]
      simp
  rw [hsurj]
  constructor
  · intro h
    unfold Function.Surjective at h
    choose f hf using h
    let e : n → n → k := fun j i => (1 : Matrix n n k) i j
    let B : Matrix n n k := Matrix.of (fun i j => f (e j) i)
    have hAB : A * B = 1 := by
      ext i j
      exact congrFun (hf (e j)) i
    intro hz
    have hd := congrArg Matrix.det hAB
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  · intro hd y
    refine ⟨A⁻¹ *ᵥ y, ?_⟩
    change A *ᵥ (A⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]

theorem rank (M : Matrix m n k) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (a : Fin r → m) (b : Fin r → n), (M.submatrix a b).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := choose_columns M r h
    have ht : r ≤ (M.submatrix id b).transpose.rank := by
      rw [Matrix.rank_transpose]
      exact hb
    obtain ⟨a, ha⟩ := choose_columns (M.submatrix id b).transpose r ht
    refine ⟨a, b, (full_rank_iff_det_ne_zero (M.submatrix a b)).mp ?_⟩
    rw [Fintype.card_fin, ← Matrix.rank_transpose]
    exact ha
  · rintro ⟨a, b, hd⟩
    have hr := (full_rank_iff_det_ne_zero (M.submatrix a b)).mpr hd
    rw [Fintype.card_fin] at hr
    exact hr.trans (M.rank_submatrix_le a b)

end RankCriteria.RankMinor

end
