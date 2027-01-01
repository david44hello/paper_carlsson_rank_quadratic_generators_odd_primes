-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.FilteredQuad

open Module

variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]
variable [Infinite k] {ι : Type*} [Fintype ι]

theorem choose (ε : ι → T →ₐ[k] k) (l : Finset ι)
    (F : Submodule k T)
    (h : ∀ j, j ∉ l → ∃ v ∈ F, (∀ i ∈ l, ε i v = 0) ∧ ε j v ≠ 0) :
    ∃ v ∈ F, (∀ i ∈ l, ε i v = 0) ∧ ∀ j ∉ l, ε j v ≠ 0 := by
  classical
  have aux : ∀ s : Finset ι, (∀ i ∈ s, i ∉ l) →
      ∃ v ∈ F, (∀ i ∈ l, ε i v = 0) ∧ ∀ j ∈ s, ε j v ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, F.zero_mem, fun i _ => map_zero (ε i), by simp⟩
    | @insert a s ha ih =>
      intro hs
      obtain ⟨v, hv, hvz, hvn⟩ :=
        ih (fun i hi => hs i (Finset.mem_insert.mpr (Or.inr hi)))
      obtain ⟨w, hw, hwz, hwa⟩ :=
        h a (hs a (Finset.mem_insert_self _ _))
      let bad : Finset k :=
        (insert a s).image (fun i => -(ε i v) / ε i w)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      have eval (i : ι) : ε i (v + c • w) = ε i v + c * ε i w := by
        change (ε i).toLinearMap (v + c • w) =
          (ε i).toLinearMap v + c * (ε i).toLinearMap w
        rw [map_add, map_smul, smul_eq_mul]
      refine ⟨v + c • w, F.add_mem hv (F.smul_mem c hw), ?_, ?_⟩
      · intro i hi
        rw [eval, hvz i hi, hwz i hi, mul_zero, add_zero]
      · intro j hj
        rw [eval]
        intro he
        by_cases hwj : ε j w = 0
        · rw [hwj, mul_zero, add_zero] at he
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact hwa hwj
          · exact hvn j hj' he
        · apply hc
          refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
          apply (div_eq_iff hwj).mpr
          calc
            -(ε j v) = -(ε j v) + (ε j v + c * ε j w) := by
              rw [he, add_zero]
            _ = c * ε j w := by
              rw [← add_assoc, neg_add_cancel, zero_add]
  obtain ⟨v, hv, hvz, hvn⟩ :=
    aux (Finset.univ \ l) (fun i hi => (Finset.mem_sdiff.mp hi).2)
  exact ⟨v, hv, hvz, fun j hj =>
    hvn j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩)⟩

end RankCriteria.FilteredQuad

end
