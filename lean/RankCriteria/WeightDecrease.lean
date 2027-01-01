-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MultiBox

@[expose] public section
noncomputable section

namespace RankCriteria.WeightDecrease

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]

private lemma sum_lower (i : ι) (c : MultiBox.Box p s ι)
    (h : MultiBox.weight c i ≠ 0) :
    (∑ j, MultiBox.weight (MultiBox.lower i c) j) + 1 =
      ∑ j, MultiBox.weight c j := by
  have aux (j : ι) :
      MultiBox.weight (MultiBox.lower i c) j + (if j = i then 1 else 0) =
        MultiBox.weight c j := by
    change MultiBox.weight c j - (if j = i then 1 else 0) +
      (if j = i then 1 else 0) = MultiBox.weight c j
    apply Nat.sub_add_cancel
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl]
      exact Nat.pos_of_ne_zero h
    · simp [hj]
  calc
    _ = (∑ j, MultiBox.weight (MultiBox.lower i c) j) +
        ∑ j : ι, (if j = i then (1 : ℕ) else 0) := by simp
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => aux j

private lemma column_vanishes (p s : ℕ) [Fact p.Prime] (l : List ι)
    (b c : MultiBox.Box p s ι)
    (hc : (∑ j, MultiBox.weight c j) < l.length) :
    (l.reverse.map (MultiBox.step p s)).prod b c = 0 := by
  induction l generalizing c with
  | nil => simp at hc
  | cons i l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : d = MultiBox.lower i c
    · subst d
      by_cases hi : MultiBox.weight c i = 0
      · simp [MultiBox.step, MultiBox.coeff, hi]
      · have hsum := sum_lower i c hi
        rw [List.length_cons] at hc
        have hlt : (∑ j, MultiBox.weight (MultiBox.lower i c) j) < l.length := by
          omega
        rw [ih (MultiBox.lower i c) hlt, zero_mul]
    · simp [MultiBox.step, hd]

theorem vanishes (p s : ℕ) [Fact p.Prime] (l : List ι) (hl : s < l.length) :
    (l.map (MultiBox.step p s)).prod = 0 := by
  apply Matrix.ext
  intro b c
  have hc : (∑ j, MultiBox.weight c j) < l.reverse.length := by
    rw [List.length_reverse]
    exact lt_of_le_of_lt c.property hl
  simpa only [List.reverse_reverse, Matrix.zero_apply] using
    column_vanishes p s l.reverse b c hc

end RankCriteria.WeightDecrease

end
