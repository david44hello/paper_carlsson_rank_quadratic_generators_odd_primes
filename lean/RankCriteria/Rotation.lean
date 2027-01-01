-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Rotation

open Module

variable {k X A : Type*} [Field k] [Fintype X]

theorem power (τ : Equiv.Perm X) (n : ℕ) (f : X → k) (x : X) :
    (pull k τ ^ n) f x = f ((τ^n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ τ]
    exact ih (τ x)

end RankCriteria.Rotation

end
