-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.StringQuotient

open Module

variable {k L V W : Type*} [Field k] [AddCommGroup L] [Module k L]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k L] [FiniteDimensional k W]

theorem bound (X : L →ₗ[k] V) (E : V →ₗ[k] W)
    (F : Submodule k V) (hF : F ≤ LinearMap.range X)
    (R : Submodule k L) (hker : LinearMap.ker (E.comp X) ≤ R)
    (hpre : F.comap X ≤ R) :
    finrank k (L ⧸ R) + finrank k (F.map E) ≤ finrank k (LinearMap.range (E.comp X)) := by
  let T := E.comp X
  let S := T.comp R.subtype
  have hmap : F.map E ≤ LinearMap.range S := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, rfl⟩ := hF hv
    have hx : x ∈ R := hpre (show x ∈ F.comap X from hv)
    exact ⟨⟨x, hx⟩, rfl⟩
  have hdim := Submodule.finrank_mono hmap
  let i : LinearMap.ker T →ₗ[k] R := Submodule.inclusion hker
  have hi : ∀ x, i x ∈ LinearMap.ker S := by
    intro x
    change T x.val = 0
    exact x.property
  let j := i.codRestrict (LinearMap.ker S) hi
  have hj : Function.Injective j := by
    intro a b hab
    exact Subtype.ext (congrArg (fun z : LinearMap.ker S => z.val.val) hab)
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  have ht := T.finrank_range_add_finrank_ker
  have hs := S.finrank_range_add_finrank_ker
  have hq := R.finrank_quotient_add_finrank
  change finrank k (L ⧸ R) + finrank k (F.map E) ≤ finrank k (LinearMap.range T)
  omega

end RankCriteria.StringQuotient

end
