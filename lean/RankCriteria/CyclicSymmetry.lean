-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicSymmetry

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private lemma intertwine_power (R G : End k V) (a : ℕ)
    (h : G * R = R^a * G) (m : ℕ) :
    G * R^m = R^(a*m) * G := by
  rw [pow_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ R m, pow_succ (R^a) m, ← mul_assoc, ih,
      mul_assoc, h, ← mul_assoc]

private lemma sum_shift {M : Type*} [AddCommGroup M]
    (f : ℕ → M) (n : ℕ) (hn : f n = f 0) :
    (∑ j ∈ Finset.range n, f (j+1)) =
      ∑ j ∈ Finset.range n, f j := by
  have hs (m : ℕ) :
      (∑ j ∈ Finset.range m, f (j+1)) + f 0 =
        (∑ j ∈ Finset.range m, f j) + f m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        add_right_comm, ih]
  have he := hs n
  rw [hn] at he
  exact add_right_cancel he

theorem scale (p : ℕ) [Fact p.Prime] [CharP k p]
    (R G : End k V) (hG : G^(p-1) = 1)
    (a : ℕ) (ha : (a:k) ≠ 0) (haper : (a:k)^(p-1) = 1)
    (h : G * R = R^a * G) :
    let z := ((p-1 : ℕ) : k)⁻¹ • ∑ j ∈ Finset.range (p-1),
      ((a:k)^j)⁻¹ • (R^(a^j) - 1)
    G*z = (a:k) • (z*G) := by
  have step (j : ℕ) :
      G * R^(a^j) = R^(a^(j+1)) * G := by
    rw [intertwine_power R G a h (a^j), pow_succ' a j]
  have orbit (j : ℕ) :
      G^j * R = R^(a^j) * G^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' G j, mul_assoc, ih, ← mul_assoc, step j,
        mul_assoc]
  have hr : R^(a^(p-1)) = R := by
    have he := orbit (p-1)
    rw [hG, one_mul, mul_one] at he
    exact he.symm
  let f : ℕ → End k V := fun j =>
    ((a:k)^j)⁻¹ • (R^(a^j) - 1)
  have hperiod : f (p-1) = f 0 := by
    simp only [f, haper, hr, pow_zero, pow_one]
  have hf (j : ℕ) :
      G * f j = (a:k) • (f (j+1) * G) := by
    have hc : (a:k) * ((a:k)^(j+1))⁻¹ = ((a:k)^j)⁻¹ := by
      rw [pow_succ (a:k) j, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ ha, one_mul]
    dsimp only [f]
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, hc,
      mul_sub, sub_mul, step j, mul_one, one_mul]
  have hshift := sum_shift f (p-1) hperiod
  let S := ∑ j ∈ Finset.range (p-1), f j
  have hsum : G * S = (a:k) • (S * G) := by
    dsimp only [S]
    rw [Finset.mul_sum]
    simp_rw [hf]
    rw [← Finset.smul_sum, ← Finset.sum_mul, hshift]
  let c := ((p-1 : ℕ) : k)⁻¹
  change G * (c • S) = (a:k) • ((c • S) * G)
  rw [mul_smul_comm, smul_mul_assoc, hsum]
  exact smul_comm c (a:k) (S * G)

end RankCriteria.CyclicSymmetry

end
