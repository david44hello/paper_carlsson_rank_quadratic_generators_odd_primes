-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordLevel

@[expose] public section
noncomputable section

namespace RankCriteria.ScalePower

open Module

open WordLevel
variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]

theorem power (x : T) (B : L →ₗ[k] T) (n s : ℕ) (y : T)
    (hy : y ∈ level x B n) : y^s ∈ level x B (n*s) := by
  have h := (WordLevel.filtered x B).2
  induction s with
  | zero => simpa using h.1
  | succ s ih =>
    rw [pow_succ,Nat.mul_succ]
    exact h.2.2.2 _ _ _ ih y hy

end RankCriteria.ScalePower

end
