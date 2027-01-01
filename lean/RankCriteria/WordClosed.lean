-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Greedy

@[expose] public section
noncomputable section

namespace RankCriteria.WordClosed

open Module

open RankCriteria.Greedy
variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq α]

private lemma insert_mem_lower (v : Finset α → V) (c : Finset α → ℕ)
    (hc : ∀ i A B, i ∉ A → i ∉ B → c A < c B → c (insert i A) < c (insert i B))
    (μ : α → End k V) (hz : ∀ i A, i ∈ A → μ i (v A) = 0)
    (hs : ∀ i A, i ∉ A → ∃ r : k, r ≠ 0 ∧ μ i (v A) = r • v (insert i A))
    (i : α) (A : Finset α) (hi : i ∉ A)
    (hA : v A ∈ lower (k := k) v c A) :
    v (insert i A) ∈ lower (k := k) v c (insert i A) := by
  let S := lower (k := k) v c (insert i A)
  have hmul : ∀ x ∈ lower (k := k) v c A, μ i x ∈ S := by
    intro x hx
    unfold lower at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨D, hD, rfl⟩ := hx
        by_cases hiD : i ∈ D
        · rw [hz i D hiD]
          exact S.zero_mem
        · obtain ⟨r, _, hr⟩ := hs i D hiD
          rw [hr]
          apply S.smul_mem
          unfold S lower
          apply Submodule.subset_span
          exact ⟨insert i D, hc i D A hiD hi hD, rfl⟩
    | zero =>
        rw [map_zero]
        exact S.zero_mem
    | add x y _ _ hx hy =>
        rw [map_add]
        exact S.add_mem hx hy
    | smul r x _ hx =>
        rw [map_smul]
        exact S.smul_mem r hx
  obtain ⟨r, hr, he⟩ := hs i A hi
  have h := hmul (v A) hA
  rw [he] at h
  have h' := S.smul_mem r⁻¹ h
  rw [← mul_smul, inv_mul_cancel₀ hr, one_smul] at h'
  exact h'

/-- Divisors of greedy monomials are greedy for a multiplicative
order and square-zero multiplication by letters. -/
theorem closed (v : Finset α → V) (c : Finset α → ℕ)
    (hc : ∀ i A B, i ∉ A → i ∉ B → c A < c B → c (insert i A) < c (insert i B))
    (μ : α → End k V) (hz : ∀ i A, i ∈ A → μ i (v A) = 0)
    (hs : ∀ i A, i ∉ A → ∃ r : k, r ≠ 0 ∧ μ i (v A) = r • v (insert i A))
    (A B : Finset α) (hAB : B ⊆ A) (hA : retained k v c A) : retained k v c B := by
  unfold retained at hA ⊢
  intro hB
  apply hA
  have aux : ∀ T : Finset α,
      v (T ∪ B) ∈ lower (k := k) v c (T ∪ B) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        rw [Finset.empty_union]
        exact hB
    | @insert i T _ ih =>
        rw [Finset.insert_union]
        by_cases hi : i ∈ T ∪ B
        · rw [Finset.insert_eq_of_mem hi]
          exact ih
        · exact insert_mem_lower v c hc μ hz hs i (T ∪ B) hi ih
  have h := aux (A \ B)
  rw [Finset.sdiff_union_of_subset hAB] at h
  exact h

end RankCriteria.WordClosed

end
