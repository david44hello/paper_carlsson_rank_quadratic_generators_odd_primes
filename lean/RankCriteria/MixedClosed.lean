-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.MixedClosed

open Module

variable {k A C P S : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P] [AddCommGroup S] [Module k S]
variable {N : Type*} [AddCommGroup N] [Module k N]

theorem closed (a : A →ₗ[k] C) (b : P →ₗ[k] S) (d : S →ₗ[k] N)
    (V : A →ₗ[k] S →ₗ[k] S) (W : C →ₗ[k] P →ₗ[k] S) (Z : C →ₗ[k] S →ₗ[k] N)
    (J : End k C) (M : End k S) (R : End k N)
    (hd : ∀ v, d (M v) = R (d v)) (hZ : ∀ x y, R (Z x y) = Z (J x) (M y))
    (z : C) (f l : S) (u : A) (q : P) (hf : d f = 0) (hl : d l = Z z f)
    (hV : ∀ x y, d y = 0 → d (V x y) = Z (a x) y)
    (hW : ∀ y, d (W z y) = -Z z (b y))
    (hu : a u = J z - z) (hq : b q = M f - f) :
    d (V u (M f) - W z q - (M l - l)) = 0 := by
  have hmf : d (M f) = 0 := by rw [hd,hf,map_zero]
  rw [map_sub,map_sub,map_sub,hV _ _ hmf,hW,hd,hl,hZ,hu,hq,map_sub,map_sub,
    LinearMap.sub_apply]
  abel

end RankCriteria.MixedClosed

end
