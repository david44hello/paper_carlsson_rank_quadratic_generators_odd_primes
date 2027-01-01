-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SlotScale

open Module

theorem ceiling (d : ℕ) :
    ((2 * ⌈Real.sqrt d⌉₊ + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt d + 4 := by
  have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (d:ℝ))
  push_cast
  linarith

end RankCriteria.SlotScale

end
