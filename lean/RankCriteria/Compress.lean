-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Compress

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- Project onto a generalized eigenspace along the other generalized eigenspaces.
The same projection works for every operator commuting with P. -/
theorem projection [IsAlgClosed k] (P : End k T) (a : k) :
    ∃ r : T →ₗ[k] ↥(P.maxGenEigenspace a),
      r.comp (P.maxGenEigenspace a).subtype = LinearMap.id ∧
      ∀ X : End k T, Commute P X →
        Commute ((P.maxGenEigenspace a).subtype.comp r) X := by
  let V := P.maxGenEigenspace a
  let W := ⨆ (b : k) (_ : b ≠ a), P.maxGenEigenspace b
  have hind : iSupIndep (fun b : k => P.maxGenEigenspace b) := by
    apply Module.End.independent_genEigenspace
  have hdis : Disjoint V W := hind a
  have hincl (b : k) (hb : b ≠ a) : P.maxGenEigenspace b ≤ W := by
    exact le_iSup₂_of_le b hb le_rfl
  have htop : (⨆ b : k, P.maxGenEigenspace b) = ⊤ := by
    apply Module.End.iSup_maxGenEigenspace_eq_top
  have hsup : V ⊔ W = ⊤ := by
    apply top_unique
    rw [← htop]
    refine iSup_le fun b => ?_
    by_cases hb : b = a
    · subst b
      exact le_sup_left
    · exact le_sup_of_le_right (hincl b hb)
  have hcompl : IsCompl V W := ⟨hdis, codisjoint_iff.mpr hsup⟩
  let r : T →ₗ[k] V := V.projectionOnto W hcompl
  have hleft (v : V) : r v = v := by
    simp [r]
  have hright (w : W) : r w = 0 := by
    simp [r]
  refine ⟨r, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    exact hleft v
  · intro X hPX
    have hstable (b : k) :
        Set.MapsTo X (P.maxGenEigenspace b) (P.maxGenEigenspace b) := by
      apply Module.End.mapsTo_maxGenEigenspace_of_comm
      exact hPX
    have hW : W ≤ W.comap X := by
      refine iSup_le fun b => iSup_le fun hb => ?_
      intro x hx
      exact hincl b hb (hstable b hx)
    let e : End k T := V.subtype.comp r
    have hfix (v : T) (hv : v ∈ V) : e v = v := by
      exact congrArg V.subtype (hleft ⟨v, hv⟩)
    have hzero (w : T) (hw : w ∈ W) : e w = 0 := by
      exact congrArg V.subtype (hright ⟨w, hw⟩)
    change e * X = X * e
    apply LinearMap.ext
    intro t
    change e (X t) = X (e t)
    have ht : t ∈ V ⊔ W := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp ht
    have hv' : X v ∈ V := hstable a hv
    have hw' : X w ∈ W := hW hw
    rw [map_add X, map_add e, map_add e, hfix (X v) hv',
      hzero (X w) hw', hfix v hv, hzero w hw, add_zero, add_zero]

omit [FiniteDimensional k T]
variable (U : Submodule k T) (r : T →ₗ[k] U)

def compress : End k T →ₗ[k] End k U where
  toFun X := r.comp (X.comp U.subtype)
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

theorem compress_one (hr : r.comp U.subtype = LinearMap.id) :
    compress U r 1 = 1 := by
  apply LinearMap.ext
  intro v
  change r (U.subtype v) = v
  exact DFunLike.congr_fun hr v

/-- Only the first factor must commute with the projection. -/
theorem compress_mul (hr : r.comp U.subtype = LinearMap.id) (X Y : End k T)
    (hc : Commute (U.subtype.comp r) X) :
    compress U r (X * Y) = compress U r X * compress U r Y ∧
    compress U r (Y * X) = compress U r Y * compress U r X := by
  have hret (v : U) : r (U.subtype v) = v :=
    DFunLike.congr_fun hr v
  have hcomm (t : T) : U.subtype (r (X t)) = X (U.subtype (r t)) :=
    DFunLike.congr_fun hc.eq t
  constructor
  · apply LinearMap.ext
    intro v
    change r (X (Y (U.subtype v))) =
      r (X (U.subtype (r (Y (U.subtype v)))))
    rw [← hcomm, hret]
  · apply LinearMap.ext
    intro v
    change r (Y (X (U.subtype v))) =
      r (Y (U.subtype (r (X (U.subtype v)))))
    rw [hcomm, hret]

end RankCriteria.Compress

end
