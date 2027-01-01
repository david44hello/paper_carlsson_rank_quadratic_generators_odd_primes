-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.KoszulRows
public import RankCriteria.CyclicNorm

@[expose] public section
noncomputable section

namespace RankCriteria.TraceSplit

open Module

open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]

private def partialNorm (M : End k V) (j : ℕ) : End k V :=
  ∑ l ∈ Finset.range j, M ^ l

private def splitMap (p : ℕ) (M P : End k V) : End k V :=
  ∑ j ∈ Finset.range p, partialNorm M j * P * M ^ (p - 1 - j)

private lemma partialNorm_succ (M : End k V) (j : ℕ) :
    partialNorm M (j + 1) = partialNorm M j + M ^ j := by
  exact Finset.sum_range_succ (fun l => M ^ l) j

private lemma mul_partialNorm (M : End k V) (j : ℕ) :
    (M - 1) * partialNorm M j = M ^ j - 1 := by
  induction j with
  | zero => simp [partialNorm]
  | succ j ih =>
    rw [partialNorm_succ, mul_add, ih, sub_mul, one_mul, pow_succ' M j]
    abel

private lemma reverse_partialNorm (M : End k V) (p : ℕ) :
    (∑ j ∈ Finset.range p, M ^ (p - 1 - j)) = partialNorm M p := by
  unfold partialNorm
  refine Finset.sum_bij (fun j _ => p - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro i hi j hj he
    rw [Finset.mem_range] at hi hj
    change p - 1 - i = p - 1 - j at he
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨p - 1 - j, Finset.mem_range.mpr (by omega), ?_⟩
    change p - 1 - (p - 1 - j) = j
    omega
  · intro j _
    rfl

private lemma mul_splitMap (p : ℕ) (M P : End k V)
    (h : (∑ j ∈ Finset.range p, M^j * P * M^(p-1-j)) = 1) :
    (M - 1) * splitMap p M P = 1 - P * partialNorm M p := by
  unfold splitMap
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range p,
        (M ^ j * P * M ^ (p - 1 - j) - P * M ^ (p - 1 - j)) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← mul_assoc, ← mul_assoc, mul_partialNorm, sub_mul, one_mul, sub_mul]
    _ = _ := by
      rw [Finset.sum_sub_distrib, h, ← Finset.mul_sum, reverse_partialNorm]

private lemma telescope (f : ℕ → End k V) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j + 1) - f j)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel

private lemma splitMap_mul (p : ℕ) (M P : End k V)
    (h : (∑ j ∈ Finset.range p, M^j * P * M^(p-1-j)) = 1) :
    splitMap p M P * (M - 1) = 1 - partialNorm M p * P := by
  let f : ℕ → End k V := fun j => partialNorm M j * P * M ^ (p - j)
  unfold splitMap
  rw [Finset.sum_mul]
  calc
    _ = ∑ j ∈ Finset.range p,
        (M ^ j * P * M ^ (p - 1 - j) - (f (j + 1) - f j)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have e₁ : p - j = p - 1 - j + 1 := by omega
      have e₂ : p - (j + 1) = p - 1 - j := by omega
      dsimp only [f]
      rw [partialNorm_succ, e₁, e₂, pow_succ M (p - 1 - j)]
      simp only [mul_sub, mul_one, add_mul, mul_assoc]
      abel
    _ = _ := by
      rw [Finset.sum_sub_distrib, h, telescope]
      simp [f, partialNorm]

private lemma commute_sum_range (f : ℕ → End k V) (n : ℕ) (T : End k V)
    (hf : ∀ j, Commute (f j) T) :
    Commute (∑ j ∈ Finset.range n, f j) T := by
  change (∑ j ∈ Finset.range n, f j) * T = T * (∑ j ∈ Finset.range n, f j)
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => (hf j).eq)

private lemma commute_splitMap (p : ℕ) (M P T : End k V)
    (hM : Commute M T) (hP : Commute P T) :
    Commute (splitMap p M P) T := by
  unfold splitMap
  apply commute_sum_range
  intro j
  have hs : Commute (partialNorm M j) T := by
    unfold partialNorm
    apply commute_sum_range
    intro l
    exact hM.pow_left l
  exact (hs.mul_left hP).mul_left (hM.pow_left (p - 1 - j))

theorem contract (p : ℕ) [Fact p.Prime] [CharP k p] (M P : End k V)
    (h : (∑ j ∈ Finset.range p, M^j * P * M^(p-1-j)) = 1) :
    ∃ H : ℕ → End k V,
      (∀ n : ℕ, 0 < n → (M-1)^jump p n * H (n-1) + H n * (M-1)^jump p (n+1) = 1) ∧
      ∀ (T : End k V), Commute M T → Commute P T → ∀ n, Commute (H n) T := by
  have hnrm : partialNorm M p = (M - 1) ^ (p - 1) :=
    (CyclicNorm.norm p M).symm
  have hL := mul_splitMap p M P h
  have hR := splitMap_mul p M P h
  rw [hnrm] at hL hR
  refine ⟨fun n => if Even n then splitMap p M P else P, ?_, ?_⟩
  · intro n hn
    by_cases he : Even n
    · have ho : ¬ Even (n - 1) ∧ ¬ Even (n + 1) := by
        simp only [Nat.even_iff] at he ⊢
        omega
      simp only [jump, if_pos he, if_neg ho.1, if_neg ho.2, pow_one]
      rw [hR, add_comm, sub_add_cancel]
    · have ho : Even (n - 1) ∧ Even (n + 1) := by
        simp only [Nat.even_iff] at he ⊢
        omega
      simp only [jump, if_neg he, if_pos ho.1, if_pos ho.2, pow_one]
      rw [hL, sub_add_cancel]
  · intro T hM hP n
    by_cases he : Even n
    · simp only [if_pos he]
      exact commute_splitMap p M P T hM hP
    · simp only [if_neg he]
      exact hP

end RankCriteria.TraceSplit

end
