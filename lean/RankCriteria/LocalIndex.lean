-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.LocalIndex

open Module

variable {k T : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]

private lemma mul_pow_eq_self (b a : T) (h : b * a = b) (n : ℕ) :
    b * a ^ n = b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, h]

private lemma rank_drop (b a : T) (hb : b ≠ 0) (ha : IsNilpotent a) :
    finrank k (LinearMap.range (Algebra.lmul k T (b * a))) <
      finrank k (LinearMap.range (Algebra.lmul k T b)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ ?_
  · intro z hz
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hz
    apply LinearMap.mem_range.mpr
    refine ⟨a * t, ?_⟩
    change b * (a * t) = b * a * t
    exact (mul_assoc b a t).symm
  · intro h
    have hmem : b ∈ LinearMap.range (Algebra.lmul k T b) := by
      apply LinearMap.mem_range.mpr
      refine ⟨1, ?_⟩
      change b * 1 = b
      exact mul_one b
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp (h hmem)
    change b * a * t = b at ht
    have hfix : b * (a * t) = b := by
      rw [← mul_assoc, ht]
    obtain ⟨n, hn⟩ := ha
    have hz := mul_pow_eq_self b (a * t) hfix n
    rw [mul_pow, hn, zero_mul, mul_zero] at hz
    exact hb hz.symm

private lemma mul_pow_zero_of_rank (a : T) (ha : IsNilpotent a)
    (s : ℕ) (b : T)
    (hd : finrank k (LinearMap.range (Algebra.lmul k T b)) ≤ s) :
    b * a ^ s = 0 := by
  induction s generalizing b with
  | zero =>
    by_cases hb : b = 0
    · simp [hb]
    · have hlt := lt_of_lt_of_le (rank_drop (k := k) b a hb ha) hd
      exact (Nat.not_lt_zero _ hlt).elim
  | succ s ih =>
    by_cases hb : b = 0
    · simp [hb]
    · have hlt := lt_of_lt_of_le (rank_drop (k := k) b a hb ha) hd
      rw [pow_succ', ← mul_assoc]
      exact ih (b * a) (Nat.le_of_lt_succ hlt)

theorem vanish (k : Type*) [Field k] (T : Type*) [CommRing T] [Algebra k T] [FiniteDimensional k T]
    (e y : T) (he : e*e=e) (hy : IsNilpotent (e*y))
    (s : ℕ) (hs : 0 < s)
    (hd : finrank k (LinearMap.range (Algebra.lmul k T e)) ≤ s) :
    e * y^s = 0 := by
  have hz := mul_pow_zero_of_rank (k := k) (e * y) hy s e hd
  have hes : e ^ s = e := by
    rw [← Nat.succ_pred_eq_of_pos hs, pow_succ']
    exact mul_pow_eq_self e e he _
  rw [mul_pow, hes, ← mul_assoc, he] at hz
  exact hz

end RankCriteria.LocalIndex

end
