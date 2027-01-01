-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorCompound
public import RankCriteria.CyclicNorm

@[expose] public section
noncomputable section

namespace RankCriteria.TensorAction

open Module

open TensorEntry
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A] [DecidableEq A]

private theorem operate_pow (t u : Matrix A A (ZMod p)) (n : ℕ) :
    operate (ZMod p) t u ^ n = operate (ZMod p) (t ^ n) (u ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, TensorCompound.identity]
  | succ n ih =>
    rw [pow_succ, ih, TensorCompound.compose, pow_succ t n, pow_succ' u n]

theorem laws {ι : Type*} (t u : ι → Matrix A A (ZMod p))
    (ht : ∀ i j, Commute (t i) (t j)) (hu : ∀ i j, Commute (u i) (u j))
    (htp : ∀ i, t i ^ p = 1) (hup : ∀ i, u i ^ p = 1) :
    let D := fun i => operate (ZMod p) (t i) (u i) - 1
    (∀ i j, Commute (D i) (D j)) ∧ ∀ i, D i ^ p = 0 := by
  intro D
  constructor
  · intro i j
    change (operate (ZMod p) (t i) (u i) - 1) *
        (operate (ZMod p) (t j) (u j) - 1) =
      (operate (ZMod p) (t j) (u j) - 1) *
        (operate (ZMod p) (t i) (u i) - 1)
    simp only [sub_mul, mul_sub, one_mul, mul_one, TensorCompound.compose]
    rw [(ht i j).eq, (hu j i).eq]
    abel
  · intro i
    let P := operate (ZMod p) (t i) (u i)
    have hP : P ^ p = 1 := by
      dsimp only [P]
      rw [operate_pow, htp i, hup i, TensorCompound.identity]
    have hp : 1 ≤ p := (Fact.out : p.Prime).pos
    change (P - 1) ^ p = 0
    calc
      (P - 1) ^ p = (P - 1) ^ (p - 1) * (P - 1) := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      _ = P ^ p - 1 := by
        rw [CyclicNorm.norm p P, geom_sum_mul]
      _ = 0 := by
        rw [hP, sub_self]

end RankCriteria.TensorAction

end
