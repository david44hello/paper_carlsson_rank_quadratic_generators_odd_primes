-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.TripleBridge

open Module

variable {k L T : Type*} [Field k] [AddCommGroup L] [Module k L]
    [AddCommGroup T] [Module k T]

/-- The mixed equations produce the triple relation for each functional
arising by contraction at x. -/
theorem specific (x : End k T) (X : L →ₗ[k] End k T)
    (hl : ∀ v, x * X v = 0) (hr : ∀ v, X v * x = 0)
    (hc : ∀ v w, Commute (X v) (X w)) (hs : x * x ≠ 0)
    (f : Dual k L) (u : End k T) (Y : L → End k T)
    (hm : ∀ v, x * Y v - Y v * x - (X v * u - u * X v) = f v • (1 : End k T))
    (hpair : ∀ v w, ∃ a : k, X v * Y w - Y w * X v - (X w * Y v - Y v * X w) =
      a • (1 : End k T)) :
    let Z := induced x X hl hr
    let P : LinearMap.ker x →ₗ[k] T ⧸ LinearMap.range x :=
      (LinearMap.range x).mkQ.comp (u.comp (LinearMap.ker x).subtype)
    ∀ v w,
      (Z w).comp (P.comp (Z v)) - (Z v).comp (P.comp (Z w)) =
        f v • Z w - f w • Z v := by
  have hright (v w : L) : X v * (Y w * x) = X w * (Y v * x) := by
    obtain ⟨a, ha⟩ := hpair v w
    have hp := congrArg (fun A : End k T => A * x) ha
    simp only [sub_mul, mul_assoc, hr, mul_zero, sub_zero,
      smul_mul_assoc, one_mul] at hp
    have hz := congrArg (fun A : End k T => x * A) hp
    simp only [mul_sub, ← mul_assoc, hl, zero_mul, sub_zero,
      mul_smul_comm] at hz
    have ha0 : a = 0 := (smul_eq_zero.mp hz.symm).resolve_right hs
    rw [ha0, zero_smul] at hp
    exact sub_eq_zero.mp hp
  have mixed (v w : L) :
      -(X w * Y v * x) - (X w * X v * u - X w * u * X v) =
        f v • X w := by
    have h := congrArg (fun A : End k T => X w * A) (hm v)
    simp only [mul_sub, ← mul_assoc, hr, zero_mul, zero_sub,
      mul_smul_comm, mul_one] at h
    exact h
  have triple (v w : L) :
      X w * u * X v - X v * u * X w = f v • X w - f w • X v := by
    rw [← mixed v w, ← mixed w v, (hc w v).eq,
      mul_assoc (X w) (Y v) x, mul_assoc (X v) (Y w) x, hright v w]
    abel
  intro Z P v w
  ext t
  change X w (u (X v t)) - X v (u (X w t)) =
    f v • X w t - f w • X v t
  exact DFunLike.congr_fun (triple v w) t

theorem bridge (x : End k T) (X : L →ₗ[k] End k T)
    (hl : ∀ v, x * X v = 0) (hr : ∀ v, X v * x = 0)
    (hc : ∀ v w, Commute (X v) (X w)) (hs : x * x ≠ 0)
    (f : Dual k L) (u : End k T) (Y : L → End k T)
    (hm : ∀ v, x * Y v - Y v * x - (X v * u - u * X v) = f v • (1 : End k T))
    (hpair : ∀ v w, ∃ a : k, X v * Y w - Y w * X v - (X w * Y v - Y v * X w) =
      a • (1 : End k T)) :
    let Z := induced x X hl hr
    ∃ P : LinearMap.ker x →ₗ[k] T ⧸ LinearMap.range x, ∀ v w,
      (Z w).comp (P.comp (Z v)) - (Z v).comp (P.comp (Z w)) =
        f v • Z w - f w • Z v := by
  let P : LinearMap.ker x →ₗ[k] T ⧸ LinearMap.range x :=
    (LinearMap.range x).mkQ.comp (u.comp (LinearMap.ker x).subtype)
  exact ⟨P,specific x X hl hr hc hs f u Y hm hpair⟩

end RankCriteria.TripleBridge

end
