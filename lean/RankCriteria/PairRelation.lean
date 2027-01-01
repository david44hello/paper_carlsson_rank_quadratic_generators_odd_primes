-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.PairRelation

open Module

variable {k D T : Type*} [Field k] [AddCommGroup D] [Module k D]
    [AddCommGroup T] [Module k T]

/-- A rank-one quadratic relation yields an inner derivation
with the stated action on generators. -/
theorem pair (X Y : D →ₗ[k] End k T) (η : D →ₗ[k] D →ₗ[k] k)
    (hc : ∀ a b, Commute (X a) (X b))
    (hm : ∀ u v, X u * Y v - Y v * X u - (X v * Y u - Y u * X v) = η u v • (1 : End k T))
    (u y : D) (huy : X u * X y = 0) (a : D) :
    (X u * Y y + Y u * X y) * X a - X a * (X u * Y y + Y u * X y) =
      η y a • X u + η u a • X y := by
  have h₁ := congrArg (fun t => X u * t) (hm y a)
  have h₂ := congrArg (fun t => t * X y) (hm u a)
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h₁ h₂
  rw [← h₁, ← h₂]
  have move₁ := congrArg (fun t => t * Y y) (hc u a).eq
  have move₂ := congrArg (fun t => Y u * t) (hc a y).eq
  have zero₁ := congrArg (fun t => t * Y a) huy
  have zero₂ := congrArg (fun t => Y a * t) huy
  simp only [zero_mul, mul_zero] at zero₁ zero₂
  simp only [mul_sub, sub_mul, add_mul, mul_add, ← mul_assoc]
  rw [← move₁, zero₁]
  rw [mul_assoc (Y u) (X a) (X y), mul_assoc (Y a) (X u) (X y), move₂, zero₂]
  rw [← mul_assoc (Y u)]
  abel

end RankCriteria.PairRelation

end
