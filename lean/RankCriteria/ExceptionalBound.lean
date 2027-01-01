-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SingularBound
public import RankCriteria.TripleBridge
public import RankCriteria.JointBounds
public import RankCriteria.DualRange
public import RankCriteria.ShortCommutator

@[expose] public section
noncomputable section

namespace RankCriteria.ExceptionalBound

open Module

variable {k T D L : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup D] [Module k D]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]

theorem bound (X : D →ₗ[k] End k T) (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (hc : ∀ a b, Commute (X a) (X b))
    (hm : ∀ η ∈ A, ∃ Y : D → End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (u : D) (hs : X u * X u ≠ 0) (hn : X u ^ (p-1) = 0)
    (ι : L →ₗ[k] D)
    (hd : ∀ v : L, v ≠ 0 → ∃ η ∈ A, η u (ι v) ≠ 0)
    (hl : ∀ v, X u * X (ι v) = 0) :
    finrank k L ≤ finrank k T / p + 1 := by
  let x := X u
  let V := X.comp ι
  have hr (v : L) : V v * x = 0 := (hc (ι v) u).eq.trans (hl v)
  let Z := TripleBridge.induced x V hl hr
  have heq : finrank k (T ⧸ LinearMap.range x) = finrank k (LinearMap.ker x) := by
    have hs' := x.finrank_range_add_finrank_ker
    have hq := (LinearMap.range x).finrank_quotient_add_finrank
    omega
  have data (f : Dual k L) : ∃ Y : D → End k T,
      (∀ v, x * Y (ι v) - Y (ι v) * x - (V v * Y u - Y u * V v) = f v • (1 : End k T)) ∧
      ∀ v w, ∃ c : k, V v * Y (ι w) - Y (ι w) * V v - (V w * Y (ι v) - Y (ι v) * V w) =
        c • (1 : End k T) := by
    obtain ⟨η,hη,hf⟩ := DualRange.surjective A u ι hd f
    obtain ⟨Y,hY⟩ := hm η hη
    exact ⟨Y,fun v => by rw [← hf]; exact hY _ _,fun v w => ⟨_,hY _ _⟩⟩
  refine SingularBound.bound Z _ heq ?_ ?_
  · intro v hv hzero
    have he : V v = 0 := by
      apply LinearMap.ext
      intro t
      have h := LinearMap.congr_fun hzero ((LinearMap.range x).mkQ t)
      exact congrArg Subtype.val h
    obtain ⟨f,hf⟩ := SingularBound.unitDual (k := k) hv
    obtain ⟨Y,hY,_⟩ := data f
    have h := hY v
    rw [he,hf,one_smul,zero_mul,mul_zero,sub_zero,sub_zero] at h
    haveI : Nontrivial T := by
      by_contra! hT
      exact hs (Subsingleton.elim _ _)
    exact ShortCommutator.impossible p x (Y (ι v)) hn h
  · intro f
    obtain ⟨Y,hY,hpair⟩ := data f
    let P := QuotientSpectrum.toQuotient x (Y u)
    have htr := TripleBridge.specific x V hl hr (fun v w => hc _ _) hs f (Y u)
      (fun v => Y (ι v)) hY hpair
    refine ⟨P,fun v w t => LinearMap.congr_fun (htr v w) t,?_⟩
    intro v hv a
    have h := hY v
    rw [hv,one_smul] at h
    have he : (P.comp (Z v)).charpoly.rootMultiplicity a ≤ finrank k T / p :=
      (Nat.le_add_left _ _).trans
        (JointBounds.multiplicities p x (V v) (Y (ι v)) (Y u) (hl v) (hr v) h a)
    rw [← LinearMap.finrank_maxGenEigenspace_eq] at he
    exact (Submodule.finrank_mono Module.End.eigenspace_le_maxGenEigenspace).trans he

end RankCriteria.ExceptionalBound

end
