-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.TensorEntry

open Module

variable {k A J : Type*} [Field k] [Fintype A] [Fintype J] [DecidableEq J]

end RankCriteria.TensorEntry

end
