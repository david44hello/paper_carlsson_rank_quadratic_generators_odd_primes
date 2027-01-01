-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SharpOperators

open Module

variable {k V Y : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

def restrict (R : Submodule k V) (N : Y →ₗ[k] End k V) : Y →ₗ[k] R →ₗ[k] V where
  toFun y := (N y).comp R.subtype
  map_add' a b := by rw [map_add]; rfl
  map_smul' a b := by rw [map_smul]; rfl

end RankCriteria.SharpOperators

end
