-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.LocalBlock

open Module

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}

/-- A surviving partially alternating evaluation has no dependence among
the selected arguments lying in the specified subspace. -/
theorem dimension (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (v : Fin s → V) (S : Submodule k V) [FiniteDimensional k S]
    (B : Finset (Fin s)) (hv : M v ≠ 0) (hm : ∀ i ∈ B, v i ∈ S)
    (ha : ∀ x : Fin s → V, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → x i = x j → M x = 0) :
    B.card ≤ finrank k S := by
  let v' : B → S := fun i => ⟨v i.val,hm _ i.property⟩
  have h : LinearIndependent k v' := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hsum i
    let f : S →ₗ[k] W := (M.toLinearMap v i.val).comp S.subtype
    have h' := congrArg f hsum
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h'
    · rw [map_smul] at h'
      have he : f (v' i) = M v := by
        change M (Function.update v i.val (v i.val)) = M v
        rw [Function.update_eq_self]
      rw [he] at h'
      exact (smul_eq_zero.mp h').resolve_right hv
    · intro j _ hj
      have hvij : j.val ≠ i.val := fun e => hj (Subtype.ext e)
      rw [map_smul]
      have he : f (v' j) = 0 := by
        change M (Function.update v i.val (v j.val)) = 0
        exact ha _ i.val i.property j.val j.property (Ne.symm hvij) (by simp [hvij])
      rw [he, smul_zero]
    · simp
  simpa using h.fintype_card_le_finrank

end RankCriteria.LocalBlock

end
