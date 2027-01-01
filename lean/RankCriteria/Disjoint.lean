-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Disjoint

open Module

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- The two quadratic polynomials have disjoint roots in characteristic
other than two or three. This form avoids explicit eigenspace decompositions. -/
theorem disjoint (L : End k M) (x : M) (c : k) (hc : c ≠ 0)
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    (hminus : L (L x + c • x) = -(2 * c) • (L x + c • x))
    (hplus : L (L x - c • x) = (2 * c) • (L x - c • x)) : x = 0 := by
  rw [map_add, map_smul] at hminus
  rw [map_sub, map_smul] at hplus
  have hL : (2 * 3 * c) • L x = 0 := by
    calc
      (2 * 3 * c) • L x =
          (L (L x) + c • L x - (-(2 * c) • (L x + c • x))) -
          (L (L x) - c • L x - (2 * c) • (L x - c • x)) := by
            module
      _ = 0 := by
        rw [hminus, hplus, sub_self, sub_self, sub_self]
  have hLx : L x = 0 :=
    (smul_eq_zero.mp hL).resolve_left (mul_ne_zero (mul_ne_zero h₂ h₃) hc)
  simp only [hLx, map_zero, smul_zero, zero_add] at hminus
  have hcx : c • x = 0 :=
    (smul_eq_zero.mp hminus.symm).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero h₂ hc))
  exact (smul_eq_zero.mp hcx).resolve_left hc

variable {D T : Type*} [AddCommGroup D] [Module k D] [AddCommGroup T] [Module k T]

/-- Spectral separation for the two principal subspaces of operator products. -/
theorem separate (X : D →ₗ[k] End k T) (u y : D) (η : D →ₗ[k] D →ₗ[k] k)
    (ha : ∀ b, η b b = 0) (hη : η u y ≠ 0)
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    (huy : X u * X y = 0) (hyu : X y * X u = 0)
    (hsub : ∀ b, ∃ a, X y * X b = X u * X a)
    (P : End k T)
    (hp : ∀ a, P * X a - X a * P = η y a • X u + η u a • X y) :
    ∀ b, X y * X b = 0 := by
  let L : End k (End k T) :=
    { toFun := fun A => P * A - A * P
      map_add' := by
        intro A B
        change P * (A + B) - (A + B) * P =
          (P * A - A * P) + (P * B - B * P)
        rw [mul_add, add_mul]
        abel
      map_smul' := by
        intro r A
        change P * (r • A) - (r • A) * P = r • (P * A - A * P)
        rw [mul_smul_comm, smul_mul_assoc, smul_sub] }
  have hmul (A B : End k T) :
      L (A * B) = L A * B + A * L B := by
    change P * (A * B) - (A * B) * P =
      (P * A - A * P) * B + A * (P * B - B * P)
    rw [sub_mul, mul_sub]
    simp only [mul_assoc]
    abel
  have hX (a : D) : L (X a) = η y a • X u + η u a • X y := hp a
  have hskew : η y u = -(η u y) := by
    have hz : η y u + η u y = 0 := by
      rw [add_comm (η y u) (η u y)]
      simpa only [map_add, LinearMap.add_apply, ha, zero_add, add_zero] using
        ha (y + u)
    calc
      η y u = (η y u + η u y) - η u y := by abel
      _ = -(η u y) := by rw [hz, zero_sub]
  have hLy : L (X y) = η u y • X y := by
    rw [hX, ha, zero_smul, zero_add]
  have hLu : L (X u) = -(η u y) • X u := by
    rw [hX, ha, zero_smul, add_zero, hskew]
  have hyy : L (X y * X y) = (2 * η u y) • (X y * X y) := by
    rw [hmul, hLy, smul_mul_assoc, mul_smul_comm, two_mul, add_smul]
  have huu : L (X u * X u) = -(2 * η u y) • (X u * X u) := by
    rw [hmul, hLu, smul_mul_assoc, mul_smul_comm, ← add_smul, ← two_mul,
      mul_neg]
  intro b
  obtain ⟨a, hba⟩ := hsub b
  have hpos : L (X y * X b) - η u y • (X y * X b) =
      η u b • (X y * X y) := by
    rw [hmul, hLy, hX b]
    simp only [smul_mul_assoc, mul_add, mul_smul_comm, hyu, smul_zero, zero_add]
    abel
  have hneg : L (X y * X b) + η u y • (X y * X b) =
      η y a • (X u * X u) := by
    rw [hba, hmul, hLu, hX a]
    simp only [smul_mul_assoc, mul_add, mul_smul_comm, huy, smul_zero, add_zero]
    rw [neg_smul]
    abel
  apply disjoint L (X y * X b) (η u y) hη h₂ h₃
  · rw [hneg, map_smul, huu]
    exact smul_comm _ _ _
  · rw [hpos, map_smul, hyy]
    exact smul_comm _ _ _

end RankCriteria.Disjoint

end
