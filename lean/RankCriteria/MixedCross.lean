-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.MixedCross

open Module

variable {k A C P S : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P] [AddCommGroup S] [Module k S]
variable {ι : Type*}

theorem compare (a : A →ₗ[k] C) (b : P →ₗ[k] S)
    (U : A →ₗ[k] P →ₗ[k] P) (V : A →ₗ[k] S →ₗ[k] S) (W : C →ₗ[k] P →ₗ[k] S)
    (hU : ∀ x y, b (U x y) = W (a x) y + V x (b y))
    (G : ι → End k A) (J : ι → End k C) (L : ι → End k P) (M : ι → End k S)
    (hm : ∀ i j f, M i (M j f) = M j (M i f))
    (hb : ∀ i v, b (L i v) = M i (b v))
    (hV : ∀ i x y, M i (V x y) = V (G i x) (M i y))
    (hW : ∀ i x y, M i (W x y) = W (J i x) (L i y))
    (z : C) (f l : S) (u : ι → A) (q : ι → P)
    (hu : ∀ i, a (u i) = J i z - z) (hq : ∀ i, b (q i) = M i f - f) (i j : ι) :
    let K := fun i => V (u i) (M i f) - W z (q i) - (M i l - l)
    let c := G i (u j) - u j - (G j (u i) - u i)
    let w := L i (q j) - q j - (L j (q i) - q i)
    b w = 0 ∧
    M i (K j) - K j - (M j (K i) - K i) =
      V c (M i (M j f)) - W z w - b (U (u i) (L i (q j)) - U (u j) (L j (q i))) := by
  intro K c w
  constructor
  · simp only [w,map_sub,hb,hq,hm j i]
    abel
  · simp only [K,c,w,map_sub,LinearMap.sub_apply,hV,hW,hU,hb,hq,hu,hm j i]
    abel

end RankCriteria.MixedCross

end
