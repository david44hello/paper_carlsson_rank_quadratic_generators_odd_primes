-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.WordOrder

open Module

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma sum_range_lt_pow (n : ℕ) :
    (∑ k ∈ Finset.range n, (2 : ℕ) ^ k) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma sum_lt_pow (idx : α → ℕ) (hi : Function.Injective idx)
    (s : Finset α) (n : ℕ) (h : ∀ i ∈ s, idx i < n) :
    (∑ i ∈ s, (2 : ℕ) ^ idx i) < 2 ^ n := by
  have hsub : s.image idx ⊆ Finset.range n := by
    intro k hk
    obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (h i his)
  calc
    (∑ i ∈ s, (2 : ℕ) ^ idx i) =
        ∑ k ∈ s.image idx, (2 : ℕ) ^ k := by
      rw [Finset.sum_image hi.injOn]
    _ ≤ ∑ k ∈ Finset.range n, (2 : ℕ) ^ k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intros
      exact Nat.zero_le _
    _ < 2 ^ n := sum_range_lt_pow n

private lemma split_sum (w : α → ℕ) (A B : Finset α) :
    (∑ i ∈ A, w i) =
      (∑ i ∈ A \ B, w i) + ∑ i ∈ A ∩ B, w i := by
  have hd : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hi').2
  have hu : (A \ B) ∪ (A ∩ B) = A := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← Finset.sum_union hd, hu]

private lemma sum_lt_of_diff (idx : α → ℕ) (hi : Function.Injective idx)
    {A B : Finset α} {x : α} (hx : x ∈ B \ A)
    (hmax : ∀ y ∈ A \ B, idx y ≤ idx x) :
    (∑ i ∈ A, (2 : ℕ) ^ idx i) < ∑ i ∈ B, (2 : ℕ) ^ idx i := by
  have hsmall : ∀ y ∈ A \ B, idx y < idx x := by
    intro y hy
    refine lt_of_le_of_ne (hmax y hy) ?_
    intro he
    have hyx : y = x := hi he
    subst y
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hlt := sum_lt_pow idx hi (A \ B) (idx x) hsmall
  have hle : (2 : ℕ) ^ idx x ≤ ∑ i ∈ B \ A, (2 : ℕ) ^ idx i := by
    exact Finset.single_le_sum (f := fun i => (2 : ℕ) ^ idx i)
      (fun _ _ => Nat.zero_le _) hx
  rw [split_sum (fun i => (2 : ℕ) ^ idx i) A B,
      split_sum (fun i => (2 : ℕ) ^ idx i) B A,
      Finset.inter_comm B A]
  omega

private lemma code_injective (idx : α → ℕ) (hi : Function.Injective idx) :
    Function.Injective (fun A : Finset α => ∑ i ∈ A, (2 : ℕ) ^ idx i) := by
  intro A B h
  change (∑ i ∈ A, (2 : ℕ) ^ idx i) = ∑ i ∈ B, (2 : ℕ) ^ idx i at h
  by_contra hne
  have hd : ((A \ B) ∪ (B \ A)).Nonempty := by
    by_contra he
    apply hne
    ext i
    constructor
    · intro hiA
      by_contra hiB
      exact he ⟨i, Finset.mem_union.mpr
        (Or.inl (Finset.mem_sdiff.mpr ⟨hiA, hiB⟩))⟩
    · intro hiB
      by_contra hiA
      exact he ⟨i, Finset.mem_union.mpr
        (Or.inr (Finset.mem_sdiff.mpr ⟨hiB, hiA⟩))⟩
  obtain ⟨x, hx, hm⟩ := Finset.exists_max_image ((A \ B) ∪ (B \ A)) idx hd
  rcases Finset.mem_union.mp hx with hx | hx
  · have hlt := sum_lt_of_diff idx hi (A := B) (B := A) hx
      (fun y hy => hm y (Finset.mem_union.mpr (Or.inr hy)))
    exact (ne_of_lt hlt) h.symm
  · have hlt := sum_lt_of_diff idx hi (A := A) (B := B) hx
      (fun y hy => hm y (Finset.mem_union.mpr (Or.inl hy)))
    exact (ne_of_lt hlt) h

theorem order (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ c : Finset α → ℕ, Function.Injective c ∧
      ∀ i A B, i ∉ A → i ∉ B → c A < c B → c (insert i A) < c (insert i B) := by
  let e := Fintype.equivFin α
  let idx : α → ℕ := fun i => (e i).val
  have hi : Function.Injective idx := by
    intro i j hij
    exact e.injective (Fin.ext hij)
  refine ⟨fun A => ∑ i ∈ A, (2 : ℕ) ^ idx i, code_injective idx hi, ?_⟩
  intro i A B hA hB h
  change (∑ j ∈ A, (2 : ℕ) ^ idx j) < ∑ j ∈ B, (2 : ℕ) ^ idx j at h
  change (∑ j ∈ insert i A, (2 : ℕ) ^ idx j) <
    ∑ j ∈ insert i B, (2 : ℕ) ^ idx j
  rw [Finset.sum_insert hA, Finset.sum_insert hB]
  omega

end RankCriteria.WordOrder

end
