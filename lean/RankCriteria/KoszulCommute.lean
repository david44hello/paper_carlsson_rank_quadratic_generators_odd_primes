-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.KoszulRows

@[expose] public section
noncomputable section

namespace RankCriteria.KoszulCommute

open Module

open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]

theorem naturality (p : ℕ) (L : ι → End k V) (g : End k V)
    (hc : ∀ i, Commute (L i) g)
    (F : (ι → ℕ) → V) (α : ι → ℕ) :
    g (delta p L F α) = delta p L (fun β => g (F β)) α := by
  change g (∑ i, term p L i F α) = ∑ i, term p L i (fun β => g (F β)) α
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  split
  · rw [map_smul]
    exact congrArg (fun z => sign k α i • z)
      (LinearMap.congr_fun ((hc i).pow_left _).eq.symm _)
  · exact map_zero _

end RankCriteria.KoszulCommute

end
