-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.WordLevel

open Module

variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]

private theorem word_mem_level (x : T) (B : L →ₗ[k] T) (n : ℕ)
    (l : List L) (a : ℕ) (hl : l.length ≤ n) :
    x^a * (l.map B).prod ∈ level x B n := by
  unfold level
  apply Submodule.subset_span
  exact ⟨l, a, hl, rfl⟩

private theorem mul_level_of_words (x c : T) (B : L →ₗ[k] T) (i j : ℕ)
    (h : ∀ (l : List L) (a : ℕ), l.length ≤ i →
      c * (x^a * (l.map B).prod) ∈ level x B j) :
    ∀ u ∈ level x B i, c * u ∈ level x B j := by
  intro u hu
  unfold level at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, a, hl, rfl⟩ := hu
    exact h l a hl
  | zero =>
    rw [mul_zero]
    exact (level x B j).zero_mem
  | add u v _ _ ihu ihv =>
    rw [mul_add]
    exact (level x B j).add_mem ihu ihv
  | smul r u _ ihu =>
    rw [mul_smul_comm]
    exact (level x B j).smul_mem r ihu

theorem filtered (x : T) (B : L →ₗ[k] T) :
    Monotone (level x B) ∧ (1:T) ∈ level x B 0 ∧
    (∀ y, B y ∈ level x B 1) ∧
    (∀ i, ∀ u ∈ level x B i, x*u ∈ level x B i) ∧
    ∀ i j, ∀ u ∈ level x B i, ∀ v ∈ level x B j, u*v ∈ level x B (i+j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    unfold level
    apply Submodule.span_mono
    rintro z ⟨l, a, hl, hz⟩
    exact ⟨l, a, hl.trans hij, hz⟩
  · simpa using word_mem_level x B 0 [] 0 le_rfl
  · intro y
    simpa using word_mem_level x B 1 [y] 0 le_rfl
  · intro i
    refine mul_level_of_words x x B i i ?_
    intro l a hl
    rw [← mul_assoc, ← pow_succ']
    exact word_mem_level x B i l (a + 1) hl
  · intro i j u hu v hv
    rw [mul_comm u v]
    refine mul_level_of_words x v B i (i + j) ?_ u hu
    intro l a hl
    rw [mul_comm v]
    refine mul_level_of_words x (x^a * (l.map B).prod) B j (i + j) ?_ v hv
    intro m b hm
    have hlen : (l ++ m).length ≤ i + j := by
      rw [List.length_append]
      exact Nat.add_le_add hl hm
    have h := word_mem_level x B (i + j) (l ++ m) (a + b) hlen
    rw [List.map_append, List.prod_append, pow_add] at h
    rw [mul_mul_mul_comm]
    exact h

end RankCriteria.WordLevel

end
