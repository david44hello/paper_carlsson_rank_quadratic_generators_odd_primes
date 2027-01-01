-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Slots

open Module

open Finset

def count {ι : Type*} [Fintype ι] (w : ι → ℕ) (r : ℕ) : ℕ :=
  (univ.filter fun i => r ≤ w i).card

private lemma count_as_sum {ι : Type*} [Fintype ι] (w : ι → ℕ) (r : ℕ) :
    count w r = ∑ i, (if r ≤ w i then 1 else 0) := by
  rw [← Finset.sum_filter]
  simp [count]

private lemma slot_bound (x n : ℕ) (hx : x ≤ 2 * 2^n + 1) :
    x ≤ 3 * (if 1 ≤ x then 1 else 0) +
      4 * ∑ j ∈ range n, 2^j * (if 2*2^j+2 ≤ x then 1 else 0) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one] at hx
    rw [Finset.range_zero, Finset.sum_empty]
    split <;> omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [pow_succ] at hx
    by_cases h : 2*2^n+2 ≤ x
    · have hpos : 1 ≤ x := by omega
      simp only [if_pos hpos, if_pos h, mul_one]
      omega
    · simp only [if_neg h, mul_zero, add_zero]
      exact ih (by omega)

theorem dyadic_slots {ι : Type*} [Fintype ι] (w : ι → ℕ) (q : ℕ)
    (hw : ∀ i, w i ≤ q) :
    (∑ i, w i) ≤ 3 * count w 1 +
      4 * ∑ j ∈ range (Nat.log 2 q + 1), 2^j * count w (2*2^j+2) := by
  have hq : q < 2 ^ (Nat.log 2 q + 1) := by
    apply Nat.lt_pow_succ_log_self
    decide
  calc
    (∑ i, w i) ≤
        ∑ i, (3 * (if 1 ≤ w i then 1 else 0) +
          4 * ∑ j ∈ range (Nat.log 2 q + 1),
            2^j * (if 2*2^j+2 ≤ w i then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      apply slot_bound
      have hi := hw i
      omega
    _ = 3 * count w 1 +
        4 * ∑ j ∈ range (Nat.log 2 q + 1), 2^j * count w (2*2^j+2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_comm]
      simp only [count_as_sum, Finset.mul_sum]

private lemma dyadic_sum (n : ℕ) :
    (∑ j ∈ range n, (2 : ℕ)^j) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma weights_le (q : ℕ) (hq : 0 < q) :
    (∑ j ∈ range (Nat.log 2 q + 1), (2 : ℕ)^j) ≤ 2*q := by
  have hpow : 2 ^ Nat.log 2 q ≤ q := by
    apply Nat.pow_log_le_self
    omega
  have h := dyadic_sum (Nat.log 2 q + 1)
  rw [pow_succ] at h
  omega

private lemma remove_cost {k x y z : ℕ} (h : k*x ≤ y+k*z) :
    k*(x-z) ≤ y := by
  rw [Nat.mul_sub]
  omega

private lemma combine_bounds {P e x y A B : ℕ} (hp : 0 < P)
    (h : (P+e)*(x-y) ≤ A*P+B*e) :
    x ≤ A+B+y := by
  have hle : (P+e)*(x-y) ≤ (P+e)*(A+B) := by
    calc
      (P+e)*(x-y) ≤ A*P+B*e := h
      _ ≤ A*P+B*e+(A*e+B*P) := by omega
      _ = (P+e)*(A+B) := by ring
  have ht : x-y ≤ A+B :=
    Nat.le_of_mul_le_mul_left hle (by omega)
  omega

private lemma numerical_bound (q d D : ℝ) (hq : 1 ≤ q) (hnd : 0 ≤ d)
    (hd : d ≤ 5*q) (hD : D ≤ 2 * Real.sqrt d + 4) :
    102*d*Real.sqrt q + 8*q*Real.sqrt d + (6+16*q) + D*q ≤
      560*q*Real.sqrt q := by
  have hq0 : 0 ≤ q := by linarith
  have hsq : 1 ≤ Real.sqrt q := by
    simpa using Real.sqrt_le_sqrt hq
  have hsd : Real.sqrt d ≤ (9/4 : ℝ) * Real.sqrt q := by
    by_contra! h
    have hpos : 0 < (9/4 : ℝ) * Real.sqrt q + Real.sqrt d := by
      linarith only [hsq, Real.sqrt_nonneg d]
    have hprod := mul_lt_mul_of_pos_right h hpos
    nlinarith only [hprod, Real.sq_sqrt hnd, Real.sq_sqrt hq0, hd, hq]
  have hDq := mul_le_mul_of_nonneg_right hD hq0
  have hroot := mul_le_mul_of_nonneg_left hsd hq0
  have hdq := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg q)
  have hqq := mul_le_mul_of_nonneg_left hsq hq0
  linarith only [hq, hDq, hroot, hdq, hqq]

theorem obstruction {ι : Type*} [Fintype ι]
    (P q d D e : ℕ) (w : ι → ℕ) (c : ℕ → ℕ) (c₀ : ℕ)
    (hp : 0 < P) (hq : 0 < q) (hd : d ≤ 5*q)
    (hD : (D : ℝ) ≤ 2 * Real.sqrt d + 4)
    (hw : ∀ i, w i ≤ q) (htotal : P + e ≤ ∑ i, w i)
    (hzero : c₀ ≤ 2*d)
    (hc : (∑ j ∈ range (Nat.log 2 q + 1), (2:ℝ)^j * (c j : ℝ)) ≤
      24*d*Real.sqrt q + 2*q*Real.sqrt d)
    (h0 : count w 1 * (P+1) ≤ c₀*P+2*e+count w 1 * (D*q))
    (hcut : ∀ j ∈ range (Nat.log 2 q + 1),
      count w (2*2^j+2) * (P+1) ≤ c j * P + 2*e + count w (2*2^j+2) * (D*q)) :
    (P : ℝ)+1 ≤ 560*q*Real.sqrt q := by
  let s := range (Nat.log 2 q + 1)
  let t := P+1-D*q
  let A := 3*c₀ + 4 * ∑ j ∈ s, (2 : ℕ)^j * c j
  let B := 6+16*q
  have hz : count w 1 * t ≤ c₀*P+2*e :=
    remove_cost h0
  have hcuts :
      (∑ j ∈ s, (2 : ℕ)^j * count w (2*2^j+2)) * t ≤
        (∑ j ∈ s, (2 : ℕ)^j * c j) * P + (2*q)*(2*e) := by
    calc
      (∑ j ∈ s, (2 : ℕ)^j * count w (2*2^j+2)) * t =
          ∑ j ∈ s, (2 : ℕ)^j * (count w (2*2^j+2) * t) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ ≤ ∑ j ∈ s, (2 : ℕ)^j * (c j * P + 2*e) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.mul_le_mul_left _ (remove_cost (hcut j hj))
      _ = (∑ j ∈ s, (2 : ℕ)^j * c j) * P +
          (∑ j ∈ s, (2 : ℕ)^j) * (2*e) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      _ ≤ (∑ j ∈ s, (2 : ℕ)^j * c j) * P + (2*q)*(2*e) :=
        Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (weights_le q hq))
  have hmul : (P+e)*t ≤ A*P+B*e := by
    calc
      (P+e)*t ≤
          (3 * count w 1 +
            4 * ∑ j ∈ s, (2 : ℕ)^j * count w (2*2^j+2)) * t :=
        Nat.mul_le_mul_right t (htotal.trans (dyadic_slots w q hw))
      _ = 3 * (count w 1 * t) +
          4 * ((∑ j ∈ s, (2 : ℕ)^j * count w (2*2^j+2)) * t) := by
        simp only [add_mul, mul_assoc]
      _ ≤ 3 * (c₀*P+2*e) +
          4 * ((∑ j ∈ s, (2 : ℕ)^j * c j) * P + (2*q)*(2*e)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 3 hz) (Nat.mul_le_mul_left 4 hcuts)
      _ = A*P+B*e := by
        dsimp [A, B]
        ring
  have hP : P+1 ≤ A+B+D*q :=
    combine_bounds (x := P+1) (y := D*q) hp hmul
  have hPr : (P : ℝ)+1 ≤ (A : ℝ)+(B : ℝ)+(D : ℝ)*q := by
    exact_mod_cast hP
  have hq' : (1 : ℝ) ≤ q := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hd' : (d : ℝ) ≤ 5*q := by
    exact_mod_cast hd
  have hsq : 1 ≤ Real.sqrt q := by
    simpa using Real.sqrt_le_sqrt hq'
  have hA : (A : ℝ) ≤ 102*d*Real.sqrt q + 8*q*Real.sqrt d := by
    have hz' : (c₀ : ℝ) ≤ 2*d := by
      exact_mod_cast hzero
    have hds := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ d by positivity)
    dsimp [A, s]
    push_cast
    linarith only [hz', hds, hc]
  have hB : (B : ℝ) = 6+16*(q : ℝ) := by
    simp [B]
  have hnum := numerical_bound (q : ℝ) (d : ℝ) (D : ℝ)
    hq' (by positivity) hd' hD
  linarith only [hPr, hA, hB, hnum]

end RankCriteria.Slots

end
