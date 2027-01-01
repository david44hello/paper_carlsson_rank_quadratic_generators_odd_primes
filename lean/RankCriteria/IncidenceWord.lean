-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.IncidenceWord

open Module

open Finset

variable {h P s : ℕ}

private lemma count_filter {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ x, if p x then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private lemma singleton_sum (u : Finset (Fin s)) :
    (∑ i : Fin s, if u = {i} then (1 : ℕ) else 0) =
      if u.card = 1 then 1 else 0 := by
  by_cases hu : u.card = 1
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hu
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      apply if_neg
      intro heq
      apply hij
      have hi : i ∈ ({j} : Finset (Fin s)) := by
        rw [heq]
        simp
      exact Finset.mem_singleton.mp hi
    · simp
  · have hne : ∀ i : Fin s, u ≠ {i} := by
      intro i hi
      apply hu
      rw [hi, Finset.card_singleton]
    simp [hne, hu]

private lemma linear_sum (t : Fin h → Fin P → Finset (Fin s)) (a : Fin h) :
    (∑ i, linear t i a) =
      ∑ b, if (t a b).card = 1 then (1 : ℕ) else 0 := by
  unfold linear
  simp only [count_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact singleton_sum (t a b)

private lemma degree_sum (t : Fin h → Fin P → Finset (Fin s)) :
    (∑ i, degree t i) = ∑ a, ∑ b, (t a b).card := by
  unfold degree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [count_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hmem : (univ.filter fun i => i ∈ t a b) = t a b := by
    ext i
    simp
  rw [← Finset.sum_filter, hmem]
  simp

theorem term (t : Fin h → Fin P → Finset (Fin s)) (ht : ∀ a b, (t a b).Nonempty) :
    (∀ a, (∑ i, linear t i a) ≤ P) ∧ (∀ i, (∑ a, linear t i a) ≤ degree t i) ∧
    ∃ e : ℕ, (∑ i, degree t i) = h*P + e ∧
      h*P ≤ (∑ i, ∑ a, linear t i a) + e := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [linear_sum]
    calc
      _ ≤ ∑ _b : Fin P, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro b _
        split <;> simp
      _ = P := by simp
  · intro i
    unfold linear degree
    apply Finset.sum_le_sum
    intro a _
    apply Finset.card_le_card
    intro b hb
    obtain ⟨hb, heq⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hb, by simp [heq]⟩
  · have hone : h * P = ∑ _a : Fin h, ∑ _b : Fin P, (1 : ℕ) := by
      simp
    have hdeg : h * P ≤ ∑ i, degree t i := by
      rw [degree_sum, hone]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact Finset.card_pos.mpr (ht a b)
    have hlin : (∑ i, ∑ a, linear t i a) =
        ∑ a, ∑ b, if (t a b).card = 1 then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact linear_sum t a
    have htwo : h * P + h * P ≤
        (∑ i, degree t i) + (∑ i, ∑ a, linear t i a) := by
      rw [degree_sum, hlin, hone]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      have hp := Finset.card_pos.mpr (ht a b)
      split <;> omega
    refine ⟨(∑ i, degree t i) - h * P, ?_, ?_⟩ <;> omega

end RankCriteria.IncidenceWord

end
