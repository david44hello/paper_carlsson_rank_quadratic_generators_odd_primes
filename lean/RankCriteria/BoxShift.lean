-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MultiBox

@[expose] public section
noncomputable section

namespace RankCriteria.BoxShift

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]

theorem columns (i : ι) (b c : Box p s ι) :
    (step p s i) b c = if b = lower i c then coeff p (weight c i) else 0 := by
  rfl

private theorem weight_lower (i j : ι) (c : Box p s ι) :
    weight (lower j c) i = weight c i - (if i = j then 1 else 0) := by
  rfl

private theorem lower_comm (i j : ι) (c : Box p s ι) :
    lower i (lower j c) = lower j (lower i c) := by
  apply Subtype.ext
  funext k
  apply Fin.ext
  change weight (lower i (lower j c)) k = weight (lower j (lower i c)) k
  simp only [weight_lower, Nat.sub_sub]
  rw [Nat.add_comm]

private theorem mul_step_apply
    (M : Matrix (Box p s ι) (Box p s ι) (ZMod p))
    (i : ι) (b c : Box p s ι) :
    (M * step p s i) b c = M b (lower i c) * coeff p (weight c i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (lower i c)]
  · rw [columns, if_pos rfl]
  · intro a _ ha
    rw [columns, if_neg ha, mul_zero]
  · simp

theorem commute (p s : ℕ) [Fact p.Prime] (i j : ι) :
    Commute (step p s i) (step p s j) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  change step p s i * step p s j = step p s j * step p s i
  apply Matrix.ext
  intro b c
  rw [mul_step_apply, mul_step_apply, columns, columns, lower_comm i j c]
  simp only [weight_lower, if_neg h, if_neg (Ne.symm h), Nat.sub_zero]
  by_cases hb : b = lower j (lower i c)
  · simp only [if_pos hb]
    exact mul_comm _ _
  · simp only [if_neg hb, zero_mul]

private theorem power_apply_eq_zero (i : ι) (n : ℕ) (b c : Box p s ι)
    (h : weight c i < n) :
    (step p s i ^ n) b c = 0 := by
  induction n generalizing c with
  | zero =>
    exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [pow_succ, mul_step_apply]
    by_cases hc : weight c i = 0
    · simp [hc, coeff]
    · have hlt : weight (lower i c) i < n := by
        rw [weight_lower, if_pos rfl]
        omega
      rw [ih (lower i c) hlt, zero_mul]

theorem power (p s : ℕ) [Fact p.Prime] (i : ι) :
    step p s i ^ p = 0 := by
  apply Matrix.ext
  intro b c
  exact power_apply_eq_zero i p b c (c.val i).isLt

end RankCriteria.BoxShift

end
