-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorEntry
public import RankCriteria.SlotMaps

@[expose] public section
noncomputable section

namespace RankCriteria.TensorBase

open Module

open TensorEntry SlotMaps
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A] [DecidableEq A]

def diagonal (p : ℕ) [Fact p.Prime] (A : Type*) [DecidableEq A] (b : A)
    (x : ZMod p → A) : ZMod p :=
  if x = pureRow p b then 1 else 0

theorem fixed (t u : Matrix A A (ZMod p)) (hinv : t * u = 1) (a b : A) :
    operate (ZMod p) t u (diagonal p A) b (pureRow p a) = diagonal p A b (pureRow p a) := by
  have hinj : Function.Injective (pureRow p : A → ZMod p → A) := by
    intro x y h
    exact congrFun h 0
  have hsum (c : A) :
      (∑ y, power (ZMod p) u y (pureRow p a) * diagonal p A c y) = u c a := by
    calc
      _ = power (ZMod p) u (pureRow p c) (pureRow p a) := by
        simp [diagonal, mul_ite]
      _ = u c a := by
        change (∏ _j : ZMod p, u c a) = u c a
        rw [Finset.prod_const, Finset.card_univ]
        exact FiniteField.pow_card (u c a)
  change (∑ c, t b c * ∑ y, power (ZMod p) u y (pureRow p a) * diagonal p A c y) = _
  simp only [hsum]
  rw [← Matrix.mul_apply, hinv, Matrix.one_apply]
  simp [diagonal, hinj.eq_iff, eq_comm]

end RankCriteria.TensorBase

end
