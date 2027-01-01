-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MultiBox
public import RankCriteria.TensorEntry

@[expose] public section
noncomputable section

namespace RankCriteria.BoxTriangle

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]
open TensorEntry

omit [Fintype ι] in
private theorem triangular_one {A k : Type*} [Fintype A] [DecidableEq A] [Field k]
    (w : A → ι → ℕ) (i : ι) :
    triangular w i (1 : Matrix A A k) := by
  constructor
  · intro b
    simp
  · intro b c h hne
    exact (h (by simp [Matrix.one_apply, hne])).elim

omit [Fintype ι] in
private theorem triangular_mul {A k : Type*} [Fintype A] [DecidableEq A] [Field k]
    {w : A → ι → ℕ} {i : ι} {t u : Matrix A A k}
    (ht : triangular w i t) (hu : triangular w i u) :
    triangular w i (t * u) := by
  constructor
  · intro b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [ht.1 b, hu.1 b, one_mul]
    · intro a _ hab
      by_cases h₁ : t b a = 0
      · rw [h₁, zero_mul]
      by_cases h₂ : u a b = 0
      · rw [h₂, mul_zero]
      have h₃ := ht.2 b a h₁ (Ne.symm hab) i
      have h₄ := hu.2 a b h₂ hab i
      rw [if_pos rfl] at h₃ h₄
      omega
    · simp
  · intro b c hbc hne j
    by_contra hbad
    apply hbc
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h₁ : t b a = 0
    · rw [h₁, zero_mul]
    by_cases h₂ : u a c = 0
    · rw [h₂, mul_zero]
    exfalso
    apply hbad
    by_cases hba : b = a
    · subst a
      exact hu.2 b c h₂ hne j
    by_cases hac : a = c
    · subst a
      exact ht.2 b c h₁ hne j
    have h₃ := ht.2 b a h₁ hba j
    have h₄ := hu.2 a c h₂ hac j
    omega

private theorem step_ne_zero {i : ι} {b c : Box p s ι}
    (h : step p s i b c ≠ 0) :
    b ≠ c ∧ ∀ j, weight b j + (if j = i then 1 else 0) ≤ weight c j := by
  have heq : b = lower i c := by
    by_contra hne
    exact h (by simp [step, hne])
  have hpos : weight c i ≠ 0 := by
    intro hz
    exact h (by simp [step, coeff, hz])
  have hw : ∀ j, weight b j + (if j = i then 1 else 0) ≤ weight c j := by
    intro j
    rw [heq]
    change weight c j - (if j = i then 1 else 0) +
      (if j = i then 1 else 0) ≤ weight c j
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl]
      omega
    · simp [hj]
  refine ⟨?_, hw⟩
  intro hbc
  have hlt := hw i
  rw [hbc, if_pos rfl] at hlt
  omega

private theorem triangular_forward (p s : ℕ) [Fact p.Prime] (i : ι) :
    triangular weight i (forward p s i) := by
  constructor
  · intro b
    have hz : step p s i b b = 0 := by
      by_contra h
      exact (step_ne_zero h).1 rfl
    simp [forward, hz]
  · intro b c h hne
    have hs : step p s i b c ≠ 0 := by
      simpa [forward, Matrix.one_apply, hne] using h
    exact (step_ne_zero hs).2

theorem triangular_pow (p s : ℕ) [Fact p.Prime] (i : ι) (r : ℕ) :
    triangular weight i (forward p s i ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact triangular_one weight i
  | succ r ih =>
    rw [pow_succ]
    exact triangular_mul ih (triangular_forward p s i)

end RankCriteria.BoxTriangle

end
