-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.LogAction

@[expose] public section
noncomputable section

namespace RankCriteria.LogSum

open Module

open RankCriteria.LogAction
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

variable {ι : Type*} [Fintype ι]

private lemma mul_expand (a b : ι → k) (X Y : ι → End k T) :
    (∑ i, a i • X i) * (∑ j, b j • Y j) =
      ∑ i, ∑ j, (a i * b j) • (X i * Y j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma mul_expand_rev (a b : ι → k) (X Y : ι → End k T) :
    (∑ j, b j • Y j) * (∑ i, a i • X i) =
      ∑ i, ∑ j, (a i * b j) • (Y j * X i) := by
  rw [mul_expand b a Y X, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_comm (b j) (a i)]

theorem commute (p : ℕ) (g : ι → (End k T)ˣ)
    (hc : ∀ i j, Commute (logOp p (g i)) (logOp p (g j))) (a b : ι → k) :
    Commute (family p g a) (family p g b) := by
  show family p g a * family p g b = family p g b * family p g a
  unfold family
  rw [mul_expand a b, mul_expand_rev a b]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [(hc i j).eq]

private lemma coords_sum [DecidableEq ι] (a : ι → k) :
    (∑ i, a i • (Pi.single i 1 : ι → k)) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

private lemma eta_expand [DecidableEq ι]
    (η : (ι → k) →ₗ[k] (ι → k) →ₗ[k] k) (a b : ι → k) :
    η a b = ∑ i, ∑ j, (a i * b j) * η (Pi.single i 1) (Pi.single j 1) := by
  conv_lhs =>
    rw [← coords_sum a, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  conv_lhs =>
    rw [← coords_sum b, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_left_comm (b j) (a i) _

theorem mixed (p : ℕ) (g : ι → (End k T)ˣ) (H : ι → End k T)
    (η : (ι → k) →ₗ[k] (ι → k) →ₗ[k] k) [DecidableEq ι]
    (hm : ∀ i j, logOp p (g i) * H j - H j * logOp p (g i) -
      (logOp p (g j) * H i - H i * logOp p (g j)) =
        η (Pi.single i 1) (Pi.single j 1) • (1 : End k T))
    (a b : ι → k) :
    family p g a * (∑ j, b j • H j) - (∑ j, b j • H j) * family p g a -
      (family p g b * (∑ i, a i • H i) - (∑ i, a i • H i) * family p g b) =
        η a b • (1 : End k T) := by
  unfold family
  simp only [mul_expand a b, mul_expand_rev a b]
  rw [eta_expand η a b]
  simp only [← Finset.sum_sub_distrib, ← smul_sub, hm, Finset.sum_smul, smul_smul]

end RankCriteria.LogSum

end
