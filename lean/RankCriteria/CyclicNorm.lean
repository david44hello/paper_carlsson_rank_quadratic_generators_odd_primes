-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicNorm

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem norm (p : ℕ) [Fact p.Prime] [CharP k p] (R : End k V) :
    (R-1)^(p-1) = ∑ j ∈ Finset.range p, R^j := by
  let X := (Polynomial.X : Polynomial k)
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  have hX : X - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h0 := congrArg (Polynomial.eval (0 : k)) he
    simp [X] at h0
  have h : (X - 1) ^ (p - 1) = ∑ j ∈ Finset.range p, X ^ j := by
    apply mul_right_cancel₀ hX
    rw [← pow_succ, Nat.sub_add_cancel hp, geom_sum_mul]
    change frobenius (Polynomial k) p (X - 1) =
      frobenius (Polynomial k) p X - 1
    rw [map_sub, map_one]
  simpa only [X, map_pow, map_sub, map_one, map_sum, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval R : Polynomial k →ₐ[k] End k V) h

end RankCriteria.CyclicNorm

end
