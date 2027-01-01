-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Orthogonal

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

/-- For a detected pair with zero product, the spectral operator commutes
with the operators of the orthogonal directions. -/
theorem commute_spectral (x z u v w y : End k T)
    (hxz : x * z = 0) (hxw : Commute x w) (hzw : Commute z w)
    (hu : x * y - y * x = w * u - u * w)
    (hv : z * y - y * z = w * v - v * w) :
    Commute (x * v + u * z) w := by
  have h : w * (x * v + u * z) - (x * v + u * z) * w = 0 := by
    calc
      _ = x * (w * v - v * w) + (w * u - u * w) * z := by
        rw [mul_add, add_mul, ← mul_assoc w x v, ← hxw.eq,
          mul_assoc u z w, hzw.eq]
        noncomm_ring
      _ = x * z * y - y * (x * z) := by
        rw [← hv, ← hu]
        noncomm_ring
      _ = 0 := by simp [hxz]
  exact (sub_eq_zero.mp h).symm

/-- Taking traces gives the extra factor for a detected pair. -/
theorem detected_dvd [FiniteDimensional k T] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x z u v : End k T) (c : k) (hc : c ≠ 0)
    (hm : (x * v - v * x) - (z * u - u * z) = c • (1 : End k T)) :
    p ∣ finrank k T := by
  have hxv : LinearMap.trace k T (x * v) = LinearMap.trace k T (v * x) := by
    apply LinearMap.trace_mul_comm
  have hzu : LinearMap.trace k T (z * u) = LinearMap.trace k T (u * z) := by
    apply LinearMap.trace_mul_comm
  have ht : c * (finrank k T : k) = 0 := by
    simpa only [map_sub, map_smul, hxv, hzu, sub_self,
      LinearMap.trace_one, smul_eq_mul] using congrArg (LinearMap.trace k T) hm.symm
  exact (CharP.cast_eq_zero_iff k p (finrank k T)).mp
    ((mul_eq_zero.mp ht).resolve_left hc)

/-- With a nonzero square, the common annihilator of the action is isotropic. -/
theorem isotropic (x z u v w : End k T) (c : k)
    (hm : (x * v - v * x) - (z * u - u * z) = c • (1 : End k T))
    (hxw : x * w = 0) (hwx : w * x = 0)
    (hzw : z * w = 0) (hwz : w * z = 0) (hw : w * w ≠ 0) :
    c = 0 := by
  have hs : c • (w * w) = 0 := by
    calc
      c • (w * w) = w * (c • (1 : End k T)) * w := by
        rw [mul_smul_comm, mul_one, smul_mul_assoc]
      _ = w * ((x * v - v * x) - (z * u - u * z)) * w := by rw [hm]
      _ = 0 := by
        simp only [mul_sub, sub_mul, ← mul_assoc, hwx, hwz, zero_mul]
        simp only [mul_assoc, hxw, hzw, mul_zero, sub_self]
  exact (smul_eq_zero.mp hs).resolve_right hw

end RankCriteria.Orthogonal

end
