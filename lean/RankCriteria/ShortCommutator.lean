-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ShortCommutator

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [Nontrivial T]

private lemma pow_commutator (x K : End k T) (hm : x * K - K * x = 1) (n : ℕ) :
    x ^ (n + 1) * K - K * x ^ (n + 1) = ((n + 1 : ℕ) : k) • x ^ n := by
  induction n with
  | zero => simp [hm]
  | succ n ih =>
    calc
      x ^ (n + 1 + 1) * K - K * x ^ (n + 1 + 1) =
          x ^ (n + 1) * (x * K - K * x) +
            (x ^ (n + 1) * K - K * x ^ (n + 1)) * x := by
              rw [pow_succ x (n + 1)]
              simp only [mul_sub, sub_mul, mul_assoc]
              abel
      _ = ((n + 1 + 1 : ℕ) : k) • x ^ (n + 1) := by
        rw [hm, mul_one, ih, smul_mul_assoc, ← pow_succ,
          Nat.cast_succ (n + 1), add_smul, one_smul, add_comm]

theorem impossible (p : ℕ) [Fact p.Prime] [CharP k p] (x K : End k T)
    (hx : x ^ (p-1) = 0) (hm : x * K - K * x = 1) : False := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hex : ∃ n : ℕ, 0 < n ∧ x ^ n = 0 :=
    ⟨p - 1, by omega, hx⟩
  let n := Nat.find hex
  have hn : 0 < n ∧ x ^ n = 0 := Nat.find_spec hex
  have hn1 : 1 ≤ n := hn.1
  have hle : n ≤ p - 1 := Nat.find_min' hex ⟨by omega, hx⟩
  have hlt : n < p := by omega
  have hnz : (n : k) ≠ 0 := by
    intro h
    have hd : p ∣ n := (CharP.cast_eq_zero_iff k p n).mp h
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hn.1 hd)
  have hc := pow_commutator x K hm (n - 1)
  rw [Nat.sub_add_cancel hn1, hn.2, zero_mul, mul_zero, sub_zero] at hc
  have hprev : x ^ (n - 1) = 0 :=
    (smul_eq_zero.mp hc.symm).resolve_left hnz
  have hpos : 0 < n - 1 := by
    by_contra h
    have he : n - 1 = 0 := by omega
    rw [he, pow_zero] at hprev
    exact one_ne_zero hprev
  have hmin : n ≤ n - 1 := Nat.find_min' hex ⟨hpos, hprev⟩
  omega

end RankCriteria.ShortCommutator

end
