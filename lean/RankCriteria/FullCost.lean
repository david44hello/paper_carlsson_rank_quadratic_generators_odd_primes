-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.FullCost

open Module

open Finset

/-- x and y are the outside and inside counts after the product rule.
Each occupied slot is capped at P+1, with at most P inside operations. -/
theorem full {s : ℕ} (P j L r : ℕ) (hp : 1 ≤ P) (x y : Fin s → ℕ)
    (ht : (s+j)*P + L ≤ ∑ i, (x i + y i))
    (hx : ∑ i, x i ≤ r*P + L)
    (hc : ∀ i, x i + y i ≤ P+1) (hy : ∀ i, y i ≤ P) :
    let A := univ.filter (fun i => x i + y i = P+1)
    let B := A.filter (fun i => 2 ≤ y i)
    j*P+L ≤ A.card ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*B.card := by
  intro A B
  have n (D : Finset (Fin s)) : (∑ i, if i ∈ D then 1 else 0 : ℕ) = D.card := by
    rw [← Finset.sum_filter]
    simp
  have h₁ : (∑ i, (x i + y i)) ≤ ∑ i, (P + if i ∈ A then 1 else 0) := by
    refine sum_le_sum fun i _ => ?_
    have := hc i
    simp only [A, mem_filter, mem_univ, true_and]
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, n, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h₁
  rw [sum_add_distrib] at ht
  rw [Nat.add_mul] at ht
  have hz : j*P+L ≤ A.card := by omega
  have h₂ : (∑ i, P * (if i ∈ A then 1 else 0)) ≤
      ∑ i, (x i + (P-1) * (if i ∈ B then 1 else 0)) := by
    refine sum_le_sum fun i _ => ?_
    have := hy i
    simp only [A, B, mem_filter, mem_univ, true_and]
    split_ifs <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, n, n] at h₂
  have hz' := (Nat.mul_le_mul_left P hz).trans h₂
  rw [Nat.mul_add, show P * (j*P) = j*P^2 by ring,
      show P * L = (P-1)*L+L by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]] at hz'
  exact ⟨hz,by omega⟩

end RankCriteria.FullCost

end
