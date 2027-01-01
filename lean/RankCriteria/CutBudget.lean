-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CharacterCut

@[expose] public section
noncomputable section

namespace RankCriteria.CutBudget

open Module

open Finset
variable {k T L : Type*} [Field k] [Infinite k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]

private lemma div_le_sqrt (m d : ℕ) (hm : m ≤ d) :
    ((m / (⌈Real.sqrt d⌉₊ + 1) : ℕ) : ℝ) ≤ Real.sqrt d := by
  let b : ℕ := ⌈Real.sqrt d⌉₊ + 1
  have hpos : 0 < (b : ℝ) := by
    dsimp [b]
    positivity
  have hb : Real.sqrt d ≤ (b : ℝ) := by
    refine (Nat.le_ceil (Real.sqrt d)).trans ?_
    exact_mod_cast (show ⌈Real.sqrt d⌉₊ ≤ b from Nat.le_succ _)
  have hm' : m / b * b ≤ d := (Nat.div_mul_le_self m b).trans hm
  change ((m / b : ℕ) : ℝ) ≤ Real.sqrt d
  apply le_of_mul_le_mul_right _ hpos
  calc
    ((m / b : ℕ) : ℝ) * (b : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hm'
    _ = Real.sqrt d * Real.sqrt d :=
      (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ d)).symm
    _ ≤ Real.sqrt d * (b : ℝ) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

private lemma sum_pow_two_le (q : ℕ) (hq : 0 < q) :
    (∑ i ∈ range (Nat.log 2 q + 1), (2 : ℝ)^i) ≤ 2 * (q : ℝ) := by
  have hsum : ∀ m : ℕ, (∑ i ∈ range m, (2 : ℝ)^i) + 1 = (2 : ℝ)^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  have hlogNat : 2 ^ Nat.log 2 q ≤ q := by
    apply Nat.pow_log_le_self <;> omega
  have hlog : (2 : ℝ) ^ Nat.log 2 q ≤ (q : ℝ) := by
    exact_mod_cast hlogNat
  have h := hsum (Nat.log 2 q + 1)
  rw [pow_succ] at h
  linarith

/-- A simultaneous character cut with a summable codimension bound
from filtration growth on the active components. -/
theorem budget (q d N : ℕ) (hq : 0 < q) (hd : finrank k T ≤ d)
    (hN : Nat.log 2 q < N)
    (hc : ∀ n : ℕ, 0 < n → n ≤ ⌈Real.sqrt d⌉₊ → (n : k) ≠ 0)
    (B : L →ₗ[k] End k T)
    (hcomm : ∀ u v, Commute (B u) (B v)) (hn : ∀ u, IsNilpotent (B u))
    (R : ℕ → Submodule k (Dual k L)) (hR : Antitone R) (hzero : finrank k (R 0) ≤ d)
    (r : ℕ → ℕ → ℝ) (hr : ∀ i j, 0 ≤ r i j)
    (hw : (∑ i ∈ range N, 2^i * ∑ j ∈ range N, r i j) ≤ 24*d*Real.sqrt q)
    (hcovers : ∀ i ∈ range N, (finrank k (R (i+1)) : ℝ) ≤ ∑ j ∈ range N, r i j) :
    ∃ H : ℕ → Submodule k L, Monotone H ∧
      (∀ j, (∀ u ∈ H j, ∀ χ ∈ R j, χ u = 0) ∧
        ∀ l : List L, l.length = 2*⌈Real.sqrt d⌉₊+2 → (∀ u ∈ l, u ∈ H j) →
          (l.map B).prod = 0) ∧
      finrank k L - finrank k (H 0) ≤ 2*d ∧
      (∑ i ∈ range (Nat.log 2 q + 1),
         (2:ℝ)^i * ((finrank k L - finrank k (H (i+1)) : ℕ) : ℝ)) ≤
         24*d*Real.sqrt q + 2*q*Real.sqrt d := by
  obtain ⟨H, hmono, hcut⟩ :=
    CharacterCut.cut ⌈Real.sqrt d⌉₊ hc B hcomm hn R hR
  refine ⟨H, hmono, fun j => (hcut j).2, ?_, ?_⟩
  · have hdiv : finrank k T / (⌈Real.sqrt d⌉₊ + 1) ≤ d :=
      (Nat.div_le_self _ _).trans hd
    have h := (hcut 0).1
    omega
  · have hs : range (Nat.log 2 q + 1) ⊆ range N := by
      intro i hi
      exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) (Nat.succ_le_of_lt hN))
    have hdiv := div_le_sqrt (finrank k T) d hd
    have hcodim (i : ℕ) (hi : i ∈ range (Nat.log 2 q + 1)) :
        ((finrank k L - finrank k (H (i+1)) : ℕ) : ℝ) ≤
          (∑ j ∈ range N, r i j) + Real.sqrt d := by
      have h := (hcut (i+1)).1
      have hnat : finrank k L - finrank k (H (i+1)) ≤
          finrank k (R (i+1)) + finrank k T / (⌈Real.sqrt d⌉₊ + 1) := by
        apply Nat.sub_le_iff_le_add.mpr
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      refine le_trans ?_ (add_le_add (hcovers i (hs hi)) hdiv)
      exact_mod_cast hnat
    calc
      _ ≤ ∑ i ∈ range (Nat.log 2 q + 1),
            (2 : ℝ)^i * ((∑ j ∈ range N, r i j) + Real.sqrt d) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hcodim i hi) (by positivity)
      _ = (∑ i ∈ range (Nat.log 2 q + 1),
            (2 : ℝ)^i * ∑ j ∈ range N, r i j) +
          (∑ i ∈ range (Nat.log 2 q + 1), (2 : ℝ)^i) * Real.sqrt d := by
        simp only [mul_add, sum_add_distrib, Finset.sum_mul]
      _ ≤ 24*d*Real.sqrt q + 2*q*Real.sqrt d := by
        refine add_le_add (le_trans ?_ hw)
          (mul_le_mul_of_nonneg_right (sum_pow_two_le q hq) (Real.sqrt_nonneg _))
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro i _ _
        exact mul_nonneg (by positivity) (sum_nonneg fun j _ => hr i j)

end RankCriteria.CutBudget

end
