-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Greedy

open Module

variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq α]

def lower (v : Finset α → V) (c : Finset α → ℕ) (A : Finset α) : Submodule k V :=
  Submodule.span k {z | ∃ B, c B < c A ∧ z = v B}

def retained (k : Type*) [Field k] [Module k V] (v : Finset α → V) (c : Finset α → ℕ) (A : Finset α) : Prop :=
  v A ∉ lower (k := k) v c A

end RankCriteria.Greedy

end
