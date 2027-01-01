-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.LogIdentity
public import RankCriteria.LogSwap
public import RankCriteria.LogSum

@[expose] public section
noncomputable section

namespace RankCriteria.LogSection

open Module

open LogAction
variable {k T ι : Type*} [Field k] [AddCommGroup T] [Module k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Logarithmic transport of the mixed-position coboundary identity. -/
theorem entry (g u : (End k T)ˣ) (hc : Commute g.val u.val)
    (hn : (g.val - 1) ^ (p-1) = 0) (hn' : (u.val - 1) ^ (p-1) = 0)
    (H K : End k T) (c : k) (h : diff g K - diff u H = c • (1 : End k T)) :
    logOp p g * transport p u K - transport p u K * logOp p g -
      (logOp p u * transport p g H - transport p g H * logOp p u) =
      c • (1 : End k T) := by
  rw [LogIdentity.commutator, LogIdentity.commutator,
    LogSwap.difference p g u hc, LogSwap.difference p u g hc.symm,
    LogSwap.swap p u g hc.symm, ← LogIdentity.transport_sub, ← LogIdentity.transport_sub,
    h, LogIdentity.transport_smul, LogIdentity.transport_one p u hn',
    LogIdentity.transport_smul, LogIdentity.transport_one p g hn]

variable [Fintype ι] [DecidableEq ι]

/-- The algebraic change of section in Lemma 18.9 sends the given
coboundary equations to scalar mixed equations on all directions. -/
theorem section_mixed (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
    (hn : ∀ i, ((g i).val - 1) ^ (p-1) = 0)
    (η : (ι → k) →ₗ[k] (ι → k) →ₗ[k] k)
    (H : ι → End k T)
    (h : ∀ i j, diff (g i) (H j) - diff (g j) (H i) =
      η (Pi.single i 1) (Pi.single j 1) • (1 : End k T)) :
    let X := sectionMap p g
    (∀ a b, Commute (X a) (X b)) ∧ ∃ Y : (ι → k) →ₗ[k] End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T) := by
  let K := fun i => transport p (g i) (H i)
  let Y : (ι → k) →ₗ[k] End k T :=
    { toFun := fun a => ∑ i, a i • K i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  exact ⟨LogSum.commute p g (fun i j => LogIdentity.commute p _ _ (hc i j)),
    Y, LogSum.mixed p g K η (fun i j => entry p _ _ (hc i j) (hn i) (hn j) _ _ _ (h i j))⟩

end RankCriteria.LogSection

end
