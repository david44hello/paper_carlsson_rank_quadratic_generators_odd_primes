-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.OrbitSum
public import RankCriteria.MultiBox

@[expose] public section
noncomputable section

namespace RankCriteria.PureReading

open Module

open SlotMaps MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]

theorem multiplication (c : (ZMod p → Box p s ι) → ZMod p)
    (hc : ∀ x, c (rotation p _ x) = c x) (y : ι → ZMod p) :
    (∑ x, c x * ∏ j, basisFun (x j) y) = ∑ b, c (pureRow p b) * basisFun b y := by
  have hinv (x : ZMod p → Box p s ι) :
      c (rotation p _ x) * (∏ j, basisFun (rotation p _ x j) y) =
      c x * (∏ j, basisFun (x j) y) := by
    rw [hc]
    exact congrArg (fun z => c x * z)
      (Equiv.prod_comp (Equiv.subRight (1 : ZMod p)) (fun j => basisFun (x j) y))
  rw [OrbitSum.collapse _ hinv]
  simp [pureRow, ZMod.card, ZMod.pow_card]

end RankCriteria.PureReading

end
