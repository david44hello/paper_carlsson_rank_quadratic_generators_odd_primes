-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.LogAction

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

end RankCriteria.LogAction

end
