-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicData

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicCost

open Module

open CyclicData
variable {ι : Type*} [Fintype ι]

private lemma expense_double (p j : ℕ) :
    expense p (2 * j) = p * j := by
  unfold expense
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega]
  exact Nat.add_zero _

private lemma expense_bound (p a b j : ℕ) (hp : 2 ≤ p)
    (h : expense p j + b ≤ p * a) :
    j ≤ 2 * a := by
  unfold expense at h
  have hq : j / 2 ≤ a := by
    by_contra! hlt
    have hm : p * a < p * (j / 2) :=
      Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  by_cases he : j / 2 = a
  · rw [he] at h
    omega
  · omega

theorem extreme (p : ℕ) (hp : 2 ≤ p) (a b α : ι → ℕ)
    (ha : (∑ i, a i) ≤ p-1) (hn : 2*(p-1) ≤ ∑ i, α i)
    (h : ∀ i, expense p (α i) + b i ≤ p * a i) :
    (∑ i, α i) = 2*(p-1) ∧ (∑ i, a i) = p-1 ∧
      (∀ i, α i = 2*a i) ∧ b = 0 := by
  have hle : ∀ i, α i ≤ 2 * a i := by
    intro i
    exact expense_bound p (a i) (b i) (α i) hp (h i)
  have hsum : (∑ i, α i) ≤ 2 * (∑ i, a i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hle i)
  have hα : (∑ i, α i) = 2 * (p - 1) := by omega
  have hA : (∑ i, a i) = p - 1 := by omega
  have heq : ∀ i, α i = 2 * a i := by
    intro i
    by_contra hne
    have hstrict : (∑ j, α j) < ∑ j, 2 * a j := by
      apply Finset.sum_lt_sum
      · intro j _
        exact hle j
      · exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
    rw [← Finset.mul_sum] at hstrict
    omega
  refine ⟨hα, hA, heq, ?_⟩
  funext i
  change b i = 0
  have hi := h i
  rw [heq i, expense_double] at hi
  omega

theorem correction (p : ℕ) (hp : 2 ≤ p) (a : ι → ℕ) (i : ι) (hi : 0 < a i) :
    expense p (2*a i-1) + (p-1) = p*a i ∧
    (∀ j, expense p (2*a j) = p*a j) := by
  constructor
  · have hd : (2 * a i - 1) / 2 = a i - 1 := by omega
    have hm : (2 * a i - 1) % 2 = 1 := by omega
    have hpa : p * (a i - 1 + 1) = p * a i := by
      rw [show a i - 1 + 1 = a i by omega]
    rw [Nat.mul_add, Nat.mul_one] at hpa
    unfold expense
    rw [hd, hm]
    omega
  · intro j
    exact expense_double p (a j)

end RankCriteria.CyclicCost

end
