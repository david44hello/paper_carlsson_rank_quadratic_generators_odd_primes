-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.KoszulRows

open Module

variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]

def delta (p : ℕ) (L : ι → End k V) : End k ((ι → ℕ) → V) :=
  { toFun := fun F α => ∑ i, term p L i F α
    map_add' := by
      intro F G
      funext α
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by
        by_cases h : 0 < α i <;> simp [term,h,smul_add])
    map_smul' := by
      intro c F
      funext α
      simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => by
        by_cases h : 0 < α i
        · simp only [term, if_pos h, Pi.smul_apply, map_smul]
          exact smul_comm _ _ _
        · simp only [term, if_neg h, smul_zero]) }

end RankCriteria.KoszulRows

end
