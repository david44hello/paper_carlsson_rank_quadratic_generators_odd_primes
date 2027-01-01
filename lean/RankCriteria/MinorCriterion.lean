-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MinorSpan

@[expose] public section
noncomputable section

namespace RankCriteria.MinorCriterion

open Module

open MvPolynomial Matrix
variable {k ι m n : Type*} [Field k] [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [DecidableEq ι]
open MinorEntry MinorSpan

private theorem degree (Z : ι → Matrix m n k) (r : ℕ) :
    minors Z r ≤ homogeneousSubmodule ι k r := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,b,rfl⟩
  have hdeg (i : m) (j : n) : IsHomogeneous (polynomial Z i j) 1 := by
    unfold polynomial
    rw [Matrix.of_apply]
    refine IsHomogeneous.sum _ _ _ (fun x _ => ?_)
    rw [mul_comm]
    exact (isHomogeneous_X k x).C_mul _
  rw [Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul k]
  apply Submodule.smul_mem
  have h := IsHomogeneous.prod Finset.univ
    (fun j : Fin r => polynomial Z (a (σ j)) (b j)) (fun _ => 1)
    (fun j _ => hdeg _ _)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  exact h

/-- If a minor of size r below the characteristic is ever
nonzero, the r-minors span precisely the degree-r subspace. -/
theorem criterion (p : ℕ) [Fact p.Prime] [CharP k p] (Z : ι → Matrix m n k)
    (h : ∀ i : ι, ∃ P : Matrix n m k, ∀ j l : ι, Z j * P * Z l - Z l * P * Z j =
      (if l = i then Z j else 0) - (if j = i then Z l else 0)) :
    (∀ r : ℕ, 0 < r → r < p → (∃ u, r ≤ (pencil Z u).rank) →
      minors Z r = homogeneousSubmodule ι k r) ∧
    ∀ u, (pencil Z u).rank < p → ∀ v : ι → k, v ≠ 0 →
      (pencil Z u).rank ≤ (pencil Z v).rank := by
  constructor
  · intro r hr hp hu
    exact le_antisymm (degree Z r) (MinorSpan.span p Z h r hr hp hu).1
  · intro u hu v hv
    rcases Nat.eq_zero_or_pos (pencil Z u).rank with hz|hp
    · rw [hz]
      exact Nat.zero_le _
    exact (MinorSpan.span p Z h _ hp hu ⟨u,le_rfl⟩).2 v hv

end RankCriteria.MinorCriterion

end
