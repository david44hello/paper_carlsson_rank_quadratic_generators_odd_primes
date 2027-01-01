-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Words

open Module

variable {k D T : Type*} [Field k] [AddCommGroup T] [Module k T]

/-- An operator annihilating each generator annihilates the algebra they generate. -/
theorem annihilates (X : D → End k T) (A : End k T)
    (h : ∀ b, A * X b = 0) : ∀ B ∈ generated X, A * B = 0 := by
  intro B hB
  unfold generated at hB
  induction hB using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    cases l with
    | nil => simp at hl
    | cons b l =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, h b, zero_mul]
  | zero => exact mul_zero A
  | add x y _ _ hx hy =>
    rw [mul_add, hx, hy, add_zero]
  | smul c x _ hx =>
    rw [mul_smul_comm, hx, smul_zero]

private def wordSpan (X : D → End k T) (r : ℕ) : Submodule k (End k T) :=
  Submodule.span k {a | ∃ l : List D, r ≤ l.length ∧ (l.map X).prod = a}

private theorem mul_mem_wordSpan (X : D → End k T) (r s : ℕ)
    {A B : End k T} (hA : A ∈ wordSpan X r) (hB : B ∈ wordSpan X s) :
    A * B ∈ wordSpan X (r + s) := by
  unfold wordSpan at hA hB ⊢
  induction hA using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    induction hB using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨m, hm, rfl⟩ := hb
      apply Submodule.subset_span
      refine ⟨l ++ m, ?_, ?_⟩
      · rw [List.length_append]
        exact Nat.add_le_add hl hm
      · rw [List.map_append, List.prod_append]
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

private theorem pow_le_wordSpan (X : D → End k T) (r : ℕ) :
    generated X ^ r ≤ wordSpan X r := by
  induction r with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_singleton_le_iff_mem]
    unfold wordSpan
    apply Submodule.subset_span
    exact ⟨[], Nat.zero_le _, by simp⟩
  | succ r ih =>
    rw [pow_succ]
    intro a ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intros
      apply mul_mem_wordSpan X r 1
      · exact ih (by assumption)
      · change _ ∈ generated X
        assumption
    · intros
      apply Submodule.add_mem <;> assumption

private theorem long_word_zero (X : D → End k T) (n : ℕ)
    (h : ∀ (l : List D), l.length = n → ∀ b, (l.map X).prod * X b = 0)
    (l : List D) (hl : n + 1 ≤ l.length) :
    (l.map X).prod = 0 := by
  have htake : (l.take n).length = n := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hdrop : 0 < (l.drop n).length := by
    rw [List.length_drop]
    omega
  have hmem : ((l.drop n).map X).prod ∈ generated X := by
    unfold generated
    apply Submodule.subset_span
    exact ⟨l.drop n, hdrop, rfl⟩
  have heq : (l.map X).prod =
      ((l.take n).map X).prod * ((l.drop n).map X).prod := by
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  rw [heq]
  exact annihilates X _ (h (l.take n) htake) _ hmem

/-- Vanishing of all words of one fixed length forces the corresponding
power of the generated nonunital algebra to vanish. -/
theorem power (X : D → End k T) (n : ℕ)
    (h : ∀ (l : List D), l.length = n → ∀ b, (l.map X).prod * X b = 0) :
    generated X ^ (n+1) = ⊥ := by
  apply le_bot_iff.mp
  refine le_trans (pow_le_wordSpan X (n + 1)) ?_
  unfold wordSpan
  apply Submodule.span_le.mpr
  intro a ha
  obtain ⟨l, hl, rfl⟩ := ha
  rw [long_word_zero X n h l hl]
  exact Submodule.zero_mem _

end RankCriteria.Words

end
