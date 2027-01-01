-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MinorCriterion

@[expose] public section
noncomputable section

namespace RankCriteria.TripleMinors

open Module

variable {k L Q C : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq ι] [DecidableEq m] [DecidableEq n]
open MinorSpan MinorEntry MvPolynomial

theorem criterion (p : ℕ) [Fact p.Prime] [CharP k p]
    (Z : L →ₗ[k] Q →ₗ[k] C)
    (htr : ∀ f : Dual k L, ∃ P : C →ₗ[k] Q, ∀ v w,
      (Z w).comp (P.comp (Z v)) - (Z v).comp (P.comp (Z w)) =
        f v • Z w - f w • Z v)
    (e : Basis ι k L) (b : Basis n k Q) (c : Basis m k C) :
    let A := fun i => LinearMap.toMatrix b c (Z (e i))
    (∀ r : ℕ, 0 < r → r < p → (∃ u, r ≤ (pencil A u).rank) →
      minors A r = homogeneousSubmodule ι k r) ∧
    ∀ u, (pencil A u).rank < p → ∀ v : ι → k, v ≠ 0 →
      (pencil A u).rank ≤ (pencil A v).rank := by
  intro A
  apply MinorCriterion.criterion p A
  intro i
  obtain ⟨P,hP⟩ := htr (e.coord i)
  refine ⟨LinearMap.toMatrix c b P,?_⟩
  intro j l
  have he := congrArg (LinearMap.toMatrix b c) (hP (e l) (e j))
  rw [map_sub,map_sub,map_smul,map_smul,
    LinearMap.toMatrix_comp b b c,LinearMap.toMatrix_comp b b c] at he
  simp only [LinearMap.toMatrix_comp b c b] at he
  simpa [A,Matrix.mul_assoc, Finsupp.single_apply,eq_comm] using he

end RankCriteria.TripleMinors

end
