-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Dyadic

open Module

open Finset

private lemma dyadic_range_le (N : ℕ) :
    (∑ k ∈ range N, (2 : ℝ)^k) ≤ (2 : ℝ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private lemma dyadic_sum_le (s : Finset ℕ) (c b : ℝ)
    (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : ∀ k ∈ s, (2 : ℝ)^k * c ≤ b) :
    (∑ k ∈ s, (2 : ℝ)^k) * c ≤ 2 * b := by
  rcases s.eq_empty_or_nonempty with h0 | hs
  · rw [h0, Finset.sum_empty, zero_mul]
    exact mul_nonneg (by norm_num) hb
  · let m := s.max' hs
    have hm : m ∈ s := s.max'_mem hs
    have hsub : s ⊆ range (m + 1) := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' k hk))
    calc
      _ ≤ (∑ k ∈ range (m + 1), (2 : ℝ)^k) * c := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (2 : ℝ)^(m + 1) * c :=
        mul_le_mul_of_nonneg_right (dyadic_range_le (m + 1)) hc
      _ = 2 * ((2 : ℝ)^m * c) := by
        rw [pow_succ]
        ring
      _ ≤ 2 * b := mul_le_mul_of_nonneg_left (h m hm) (by norm_num)

private lemma dyadic_column_le (s : Finset ℕ) (j : ℕ) (t u : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (f : ℕ → ℝ)
    (hupper : ∀ i, f i ≤ u)
    (h : ∀ i ∈ s, (2 : ℝ)^i ≤ 4 * t * 2^j) :
    (∑ i ∈ s, (2 : ℝ)^i * f i) ≤ 8 * t * (2^j * u) := by
  calc
    _ ≤ ∑ i ∈ s, (2 : ℝ)^i * u := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact mul_le_mul_of_nonneg_left (hupper i) (by positivity)
    _ = (∑ i ∈ s, (2 : ℝ)^i) * u := by
      rw [Finset.sum_mul]
    _ ≤ 2 * (4 * t * 2^j * u) := by
      refine dyadic_sum_le s u (4 * t * 2^j * u) hu (by positivity) ?_
      intro i hi
      exact mul_le_mul_of_nonneg_right (h i hi) hu
    _ = 8 * t * (2^j * u) := by ring

private lemma dyadic_row_le (s : Finset ℕ) (i : ℕ) (t g : ℝ)
    (ht : 1 ≤ t) (hg : 0 ≤ g) (f : ℕ → ℝ)
    (hgap : ∀ j, j + 3 ≤ i → f j * ((2 : ℝ)^i)^2 ≤ 8 * 2^j * g)
    (h : ∀ j ∈ s, ¬ ((2 : ℝ)^i ≤ 4 * t * 2^j)) :
    (∑ j ∈ s, (2 : ℝ)^i * f j) * t ≤ 4 * g := by
  have ht0 : 0 ≤ t := by linarith
  have hs : (∑ j ∈ s, (2 : ℝ)^j) * (4 * t) ≤ 2 * (2 : ℝ)^i := by
    refine dyadic_sum_le s (4 * t) ((2 : ℝ)^i) (by positivity)
      (by positivity) ?_
    intro j hj
    rw [mul_comm]
    exact (lt_of_not_ge (h j hj)).le
  have hji : ∀ j ∈ s, j + 3 ≤ i := by
    intro j hj
    by_contra hbad
    have hij : i ≤ j + 2 := by omega
    apply h j hj
    calc
      (2 : ℝ)^i ≤ (2 : ℝ)^(j + 2) :=
        pow_le_pow_right₀ (by norm_num) hij
      _ = 4 * 1 * (2 : ℝ)^j := by
        rw [pow_add]
        ring
      _ ≤ 4 * t * (2 : ℝ)^j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
  have hb :
      (∑ j ∈ s, f j) * ((2 : ℝ)^i)^2 ≤
        8 * (∑ j ∈ s, (2 : ℝ)^j) * g := by
    calc
      _ = ∑ j ∈ s, f j * ((2 : ℝ)^i)^2 := by
        rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ s, 8 * (2 : ℝ)^j * g := by
        refine Finset.sum_le_sum ?_
        intro j hj
        exact hgap j (hji j hj)
      _ = 8 * (∑ j ∈ s, (2 : ℝ)^j) * g := by
        rw [Finset.mul_sum, Finset.sum_mul]
  refine le_of_mul_le_mul_right ?_ (show 0 < (2 : ℝ)^i by positivity)
  calc
    _ = ((∑ j ∈ s, f j) * ((2 : ℝ)^i)^2) * t := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (8 * (∑ j ∈ s, (2 : ℝ)^j) * g) * t :=
      mul_le_mul_of_nonneg_right hb ht0
    _ = ((∑ j ∈ s, (2 : ℝ)^j) * (4 * t)) * (2 * g) := by ring
    _ ≤ (2 * (2 : ℝ)^i) * (2 * g) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 4 * g * (2 : ℝ)^i := by ring

/-- Total active rank in the double dyadic decomposition. The row index
is log₂(a) and the column index is log₂(s). The same G controls every column. -/
theorem weighted (N : ℕ) (d q : ℝ) (hd : 0 ≤ d) (hq : 1 ≤ q)
    (r : ℕ → ℕ → ℝ) (n G : ℕ → ℝ) (hr : ∀ i j, 0 ≤ r i j)
    (hn : ∀ i, 0 ≤ n i) (hg : ∀ i, 0 ≤ G i)
    (hsize : (∑ j ∈ range N, 2^j * n j) ≤ 2*d)
    (hbudget : (∑ i ∈ range N, G i) ≤ d*q)
    (hupper : ∀ i j, r i j ≤ n j)
    (hgap : ∀ i j, j + 3 ≤ i → r i j * (2^i)^2 ≤ 8 * 2^j * G i) :
    (∑ i ∈ range N, 2^i * ∑ j ∈ range N, r i j) ≤ 24*d*Real.sqrt q := by
  classical
  let t := Real.sqrt q
  have ht : 1 ≤ t := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have ht2 : t^2 = q := Real.sq_sqrt (by linarith)
  let A (j : ℕ) := (range N).filter fun i => (2 : ℝ)^i ≤ 4 * t * 2^j
  let B (i : ℕ) := (range N).filter fun j => ¬ ((2 : ℝ)^i ≤ 4 * t * 2^j)
  have hsplit :
      (∑ i ∈ range N, (2 : ℝ)^i * ∑ j ∈ range N, r i j) =
        (∑ j ∈ range N, ∑ i ∈ A j, (2 : ℝ)^i * r i j) +
        (∑ i ∈ range N, ∑ j ∈ B i, (2 : ℝ)^i * r i j) := by
    symm
    simp only [A, B, Finset.sum_filter]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h : (2 : ℝ)^i ≤ 4 * t * 2^j
    · rw [if_pos h, if_neg (not_not.mpr h), add_zero]
    · rw [if_neg h, if_pos h, zero_add]
  have hA :
      (∑ j ∈ range N, ∑ i ∈ A j, (2 : ℝ)^i * r i j) ≤ 16 * d * t := by
    calc
      _ ≤ ∑ j ∈ range N, 8 * t * ((2 : ℝ)^j * n j) := by
        refine Finset.sum_le_sum ?_
        intro j _
        refine dyadic_column_le (A j) j t (n j) ht0.le (hn j)
          (fun i => r i j) (fun i => hupper i j) ?_
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      _ = 8 * t * (∑ j ∈ range N, (2 : ℝ)^j * n j) := by
        rw [Finset.mul_sum]
      _ ≤ 8 * t * (2 * d) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = 16 * d * t := by ring
  have hB :
      (∑ i ∈ range N, ∑ j ∈ B i, (2 : ℝ)^i * r i j) ≤ 4 * d * t := by
    refine le_of_mul_le_mul_right ?_ ht0
    calc
      _ = ∑ i ∈ range N, (∑ j ∈ B i, (2 : ℝ)^i * r i j) * t := by
        rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ range N, 4 * G i := by
        refine Finset.sum_le_sum ?_
        intro i _
        refine dyadic_row_le (B i) i t (G i) ht (hg i) (r i) (hgap i) ?_
        intro j hj
        exact (Finset.mem_filter.mp hj).2
      _ = 4 * (∑ i ∈ range N, G i) := by
        rw [Finset.mul_sum]
      _ ≤ 4 * (d * q) :=
        mul_le_mul_of_nonneg_left hbudget (by norm_num)
      _ = 4 * d * t * t := by
        rw [← ht2]
        ring
  rw [hsplit]
  change _ ≤ 24 * d * t
  calc
    _ ≤ 16 * d * t + 4 * d * t := add_le_add hA hB
    _ = 20 * (d * t) := by ring
    _ ≤ 24 * (d * t) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hd ht0.le)
    _ = 24 * d * t := by ring

end RankCriteria.Dyadic

end
