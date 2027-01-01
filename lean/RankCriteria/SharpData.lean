-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SharpData

open Module

variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]

end RankCriteria.SharpData

end
