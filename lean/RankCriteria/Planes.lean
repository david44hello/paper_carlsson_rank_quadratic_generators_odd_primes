-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Planes

open Module

variable {k X Y V W : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k V] [FiniteDimensional k W]

theorem plane_flip (F : X →ₗ[k] Y →ₗ[k] V) : plane F.flip = plane F := by
  apply congrArg (Submodule.span k)
  ext z
  exact ⟨fun ⟨x,y,h⟩ => ⟨y,x,h⟩,fun ⟨x,y,h⟩ => ⟨y,x,h⟩⟩

end RankCriteria.Planes

end
