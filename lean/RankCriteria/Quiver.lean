-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Quiver

open Module

variable {k U V : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

def Compatible (X Y : U →ₗ[k] V) (P : End k U) (Q : End k V) : Prop :=
  (∀ u, X (P u) = Q (X u)) ∧ ∀ u, Y (P u) = Q (Y u)

def Indecomposable (X Y : U →ₗ[k] V) : Prop :=
  ∀ (P : End k U) (Q : End k V), Compatible X Y P Q → P * P = P → Q * Q = Q →
    (P = 0 ∧ Q = 0) ∨ (P = 1 ∧ Q = 1)

def Rigid (X Y : U →ₗ[k] V) : Prop :=
  ∀ (P : End k U) (Q : End k V), Compatible X Y P Q → IsNilpotent P →
    IsNilpotent Q → P = 0 ∧ Q = 0

def NoSplit (X Y : End k U) : Prop :=
  ∀ P : End k U, Commute P X → Commute P Y → P * P = P → P = 0 ∨ P = 1

def block (X Y : End k U) : Submodule k U := LinearMap.range X ⊔ LinearMap.range Y

end RankCriteria.Quiver

end
