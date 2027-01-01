-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Asymptotic

open Module

/-- A uniform explicit threshold for the generator criterion. -/
theorem threshold (p m : ℕ) (hp : 1000000 ≤ p)
    (hm : (m : ℝ) ≤ (p : ℝ)^((5:ℝ)/3) / 100) :
    let q := (m+p-1)/p
    560 * (q : ℝ) * Real.sqrt q < (p : ℝ) := by
  let q := (m+p-1)/p
  change 560 * (q : ℝ) * Real.sqrt q < (p : ℝ)
  have hpR : (1000000 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by
    linarith only [hpR]
  let x := (p : ℝ) ^ ((2 : ℝ) / 3)
  have hx0 : 0 < x := by
    exact Real.rpow_pos_of_pos hp0 _
  have hx3 : x ^ 3 = (p : ℝ) ^ 2 := by
    calc
      x ^ 3 = x ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast x 3).symm
      _ = (p : ℝ) ^ (((2 : ℝ) / 3) * ((3 : ℕ) : ℝ)) :=
        (Real.rpow_mul hp0.le _ _).symm
      _ = (p : ℝ) ^ ((2 : ℕ) : ℝ) := by
        rw [show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
      _ = (p : ℝ) ^ 2 := Real.rpow_natCast _ _
  have hxlow : 1000 ≤ x := by
    by_contra! h
    have hbad : (1000000 : ℝ) ^ 2 ≤ (1000 : ℝ) ^ 3 := by
      calc
        (1000000 : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hpR 2
        _ = x ^ 3 := hx3.symm
        _ ≤ (1000 : ℝ) ^ 3 := pow_le_pow_left₀ hx0.le h.le 3
    norm_num at hbad
  have hp53 : (p : ℝ) ^ ((5 : ℝ) / 3) = x * (p : ℝ) := by
    dsimp only [x]
    rw [show (5 : ℝ) / 3 = (2 : ℝ) / 3 + 1 by norm_num,
      Real.rpow_add hp0, Real.rpow_one]
  rw [hp53] at hm
  have hqp : q * p ≤ m + p := by
    exact (Nat.div_mul_le_self (m + p - 1) p).trans (Nat.sub_le _ _)
  have hqpR : (q : ℝ) * (p : ℝ) ≤ (m : ℝ) + (p : ℝ) := by
    exact_mod_cast hqp
  have hqbase : (q : ℝ) ≤ x / 100 + 1 := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h hp0
    have hle : (q : ℝ) * (p : ℝ) ≤ (x / 100 + 1) * (p : ℝ) := by
      calc
        (q : ℝ) * (p : ℝ) ≤ (m : ℝ) + (p : ℝ) := hqpR
        _ ≤ x * (p : ℝ) / 100 + (p : ℝ) := add_le_add hm le_rfl
        _ = (x / 100 + 1) * (p : ℝ) := by ring
    exact (not_le_of_gt hlt) hle
  have hq : (q : ℝ) ≤ (11 / 1000 : ℝ) * x := by
    linarith only [hqbase, hxlow]
  have hcube : (q : ℝ) ^ 3 ≤ ((11 / 1000 : ℝ) * x) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg q) hq 3
  rw [mul_pow, hx3] at hcube
  have hp2 : 0 < (p : ℝ) ^ 2 := by positivity
  have hsquare :
      (560 * (q : ℝ) * Real.sqrt q) ^ 2 < (p : ℝ) ^ 2 := by
    calc
      (560 * (q : ℝ) * Real.sqrt q) ^ 2 =
          (560 : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
        ring
      _ ≤ (560 : ℝ) ^ 2 * ((11 / 1000 : ℝ) ^ 3 * (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ = ((560 : ℝ) ^ 2 * (11 / 1000 : ℝ) ^ 3) * (p : ℝ) ^ 2 := by
        ring
      _ < 1 * (p : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right (by norm_num) hp2
      _ = (p : ℝ) ^ 2 := one_mul _
  by_contra! h
  exact (not_le_of_gt hsquare) (pow_le_pow_left₀ hp0.le h 2)

/-- A thin middle layer follows by summing the successive quotients. -/
theorem middle (p q m : ℕ) (g : ℕ → ℕ) (hq : 0 < q) (hm : m ≤ p*q)
    (hs : (∑ i ∈ Finset.range p, g i) ≤ m)
    (hp : 560 * (q : ℝ) * Real.sqrt q < (p : ℝ)) :
    ∃ t, p ≤ 4*t ∧ 2*t ≤ p ∧ g t ≤ 5*q ∧ 5*q < t ∧ t + g t + 1 ≤ p - 1 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt q := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq1
  have hp' : 560 * q < p := by
    have hreal : 560 * (q : ℝ) < (p : ℝ) := by
      calc
        560 * (q : ℝ) = 560 * (q : ℝ) * 1 := (mul_one _).symm
        _ ≤ 560 * (q : ℝ) * Real.sqrt q :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ < (p : ℝ) := hp
    exact_mod_cast hreal
  let s := Finset.Icc ((p + 3) / 4) (p / 2)
  have hsub : s ⊆ Finset.range p := by
    intro i hi
    have hi' : (p + 3) / 4 ≤ i ∧ i ≤ p / 2 :=
      Finset.mem_Icc.mp hi
    exact Finset.mem_range.mpr (by omega)
  have hcard : p < 5 * s.card := by
    dsimp only [s]
    rw [Nat.card_Icc]
    omega
  by_contra h
  have hlarge : ∀ t ∈ s, 5 * q ≤ g t := by
    intro t ht
    have ht' : (p + 3) / 4 ≤ t ∧ t ≤ p / 2 :=
      Finset.mem_Icc.mp ht
    by_contra! hsmall
    apply h
    exact ⟨t, by omega, by omega, by omega, by omega, by omega⟩
  have hsum : s.card * (5 * q) ≤ p * q := by
    calc
      s.card * (5 * q) = ∑ _i ∈ s, 5 * q := by simp
      _ ≤ ∑ i ∈ s, g i := Finset.sum_le_sum hlarge
      _ ≤ ∑ i ∈ Finset.range p, g i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => Nat.zero_le (g i))
      _ ≤ p * q := hs.trans hm
  have hgt : p * q < s.card * (5 * q) := by
    calc
      p * q < (5 * s.card) * q := Nat.mul_lt_mul_of_pos_right hcard hq
      _ = s.card * (5 * q) := by ring
  exact (not_le_of_gt hgt) hsum

end RankCriteria.Asymptotic

end
