-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorEntry
public import RankCriteria.SlotMaps

@[expose] public section
noncomputable section

namespace RankCriteria.TensorTerminal

open Module

open TensorEntry SlotMaps
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A] [DecidableEq A]

def column (a : A) (v : A → ZMod p) (b : A) (x : ZMod p → A) : ZMod p :=
  if x = pureRow p a then v b else 0

private theorem power_pure (u : Matrix A A (ZMod p)) (a : A)
    (ht : ∀ b, u a b = if b = a then 1 else 0)
    (x : ZMod p → A) :
    TensorEntry.power (ZMod p) u (pureRow p a) x =
      if x = pureRow p a then 1 else 0 := by
  by_cases hx : x = pureRow p a
  · subst x
    simp [TensorEntry.power, pureRow, ht]
  · rw [if_neg hx]
    have h : ∃ j, x j ≠ a := by
      by_contra! h
      apply hx
      funext j
      exact h j
    obtain ⟨j, hj⟩ := h
    change (∏ i, u a (x i)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [ht, if_neg hj]

private theorem operate_column (t u : Matrix A A (ZMod p)) (a : A)
    (ht : ∀ b, u a b = if b = a then 1 else 0)
    (v : A → ZMod p) :
    operate (ZMod p) t u (column a v) = column a (t.mulVec v) := by
  funext b x
  change (∑ c, t b c * ∑ y, TensorEntry.power (ZMod p) u y x * column a v c y) =
    column a (t.mulVec v) b x
  have hsum (c : A) :
      (∑ y, TensorEntry.power (ZMod p) u y x * column a v c y) =
        TensorEntry.power (ZMod p) u (pureRow p a) x * v c := by
    rw [Finset.sum_eq_single (pureRow p a)]
    · simp [column]
    · intro y _ hy
      simp [column, hy]
    · simp
  simp only [hsum, power_pure u a ht]
  by_cases hx : x = pureRow p a
  · simp [column, hx, Matrix.mulVec, dotProduct]
  · simp [column, hx]

private theorem shift_once (t u : Matrix A A (ZMod p)) (a : A)
    (ht : ∀ b, u a b = if b = a then 1 else 0)
    (v : A → ZMod p) :
    (operate (ZMod p) t u - 1) (column a v) =
      column a ((t - 1).mulVec v) := by
  change operate (ZMod p) t u (column a v) - column a v =
    column a ((t - 1).mulVec v)
  rw [operate_column t u a ht v, Matrix.sub_mulVec, Matrix.one_mulVec]
  funext b x
  by_cases hx : x = pureRow p a <;> simp [column, hx]

theorem shift (t u : Matrix A A (ZMod p)) (a : A)
    (ht : ∀ b, u a b = if b = a then 1 else 0)
    (v : A → ZMod p) (n : ℕ) :
    ((operate (ZMod p) t u - 1)^n) (column a v) =
      column a (((t-1)^n).mulVec v) := by
  induction n with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, Matrix.one_mulVec]
  | succ n ih =>
    rw [pow_succ', pow_succ' (t - 1), Module.End.mul_apply, ih,
      shift_once t u a ht, Matrix.mulVec_mulVec]

end RankCriteria.TensorTerminal

end
