-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.PeriodicNorm

open Module

variable {ι R : Type*} [Fintype ι] [CommRing R]

private theorem geom_sum_eq_pow (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) :
    (∑ j ∈ Finset.range p, (1 + x)^j) = x^(p-1) := by
  have hp : p.Prime := Fact.out
  have hF :
      (1 + (Polynomial.X : Polynomial R))^p =
        (1 : Polynomial R)^p + Polynomial.X^p :=
    map_add (frobenius (Polynomial R) p) 1 Polynomial.X
  have hmul :
      (∑ j ∈ Finset.range p, (1 + Polynomial.X : Polynomial R)^j) *
          Polynomial.X =
        (Polynomial.X : Polynomial R)^(p-1) * Polynomial.X := by
    calc
      _ = (1 + (Polynomial.X : Polynomial R))^p - 1 := by
        simpa only [add_sub_cancel_left] using
          (geom_sum_mul (1 + (Polynomial.X : Polynomial R)) p)
      _ = (Polynomial.X : Polynomial R)^p := by
        rw [hF, one_pow, add_sub_cancel_left]
      _ = _ := by
        rw [← pow_succ, Nat.sub_add_cancel hp.pos]
  have hpoly :
      (∑ j ∈ Finset.range p, (1 + Polynomial.X : Polynomial R)^j) =
        (Polynomial.X : Polynomial R)^(p-1) := by
    apply Polynomial.ext
    intro n
    simpa only [Polynomial.coeff_mul_X] using
      congrArg (fun f : Polynomial R => f.coeff (n + 1)) hmul
  have hX : Polynomial.evalRingHom x Polynomial.X = x := by
    change Polynomial.eval x Polynomial.X = x
    simp
  simpa only [map_sum, map_pow, map_add, map_one, hX] using
    congrArg (Polynomial.evalRingHom x) hpoly

private theorem prod_pow_mem (J : Ideal R) (y : ι → J) (n : ℕ) (s : Finset ι) :
    (∏ i ∈ s, (y i).val^n) ∈ J^(s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Ideal.one_eq_top]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_mul, Nat.one_mul, Nat.add_comm, pow_add]
    apply Ideal.mul_mem_mul
    · apply Ideal.pow_mem_pow
      exact (y i).property
    · exact ih

theorem formula (p : ℕ) [Fact p.Prime] [CharP R p] (J : Ideal R) (y : ι → J) :
    (∏ i, ∑ j ∈ Finset.range p, (1 + (y i).val)^j) =
      (∏ i, (y i).val^(p-1)) ∧
    (∏ i, ∑ j ∈ Finset.range p, (1 + (y i).val)^j) ∈
      J^(Fintype.card ι * (p-1)) := by
  have heq :
      (∏ i, ∑ j ∈ Finset.range p, (1 + (y i).val)^j) =
        (∏ i, (y i).val^(p-1)) := by
    apply Finset.prod_congr rfl
    intro i _
    exact geom_sum_eq_pow p (y i).val
  refine ⟨heq, ?_⟩
  rw [heq]
  simpa only [Finset.card_univ] using
    prod_pow_mem J y (p - 1) Finset.univ

end RankCriteria.PeriodicNorm

end
