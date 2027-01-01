-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.FrobeniusSpan

open Module

variable {p : ℕ} [Fact p.Prime] {k V : Type*} [Field k] [Ring V] [Algebra k V] [CharP V p]

private lemma commute_span_right {S : Set V} {x : V}
    (hx : ∀ y ∈ S, Commute x y) {y : V} (hy : y ∈ Submodule.span k S) :
    Commute x y := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact hx y hy
  | zero =>
    show x * 0 = 0 * x
    rw [mul_zero, zero_mul]
  | add y z _ _ ihy ihz =>
    show x * (y + z) = (y + z) * x
    rw [mul_add, add_mul, ihy.eq, ihz.eq]
  | smul a y _ ih =>
    show x * (a • y) = (a • y) * x
    rw [mul_smul_comm, smul_mul_assoc, ih.eq]

private lemma commute_span {S : Set V}
    (hc : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    {x y : V} (hx : x ∈ Submodule.span k S) (hy : y ∈ Submodule.span k S) :
    Commute x y := by
  refine commute_span_right ?_ hy
  intro z hz
  exact (commute_span_right (hc z hz) hx).symm

theorem power (S : Set V) (F : Submodule k V) (h : ∀ x ∈ S, x^p ∈ F)
    (hc : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    ∀ z ∈ Submodule.span k S, z^p ∈ F := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero =>
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact F.zero_mem
  | add x y hx hy ihx ihy =>
    have hxy := commute_span hc hx hy
    have hadd : (x + y)^p = x^p + y^p := by
      apply add_pow_char_of_commute p
      exact hxy
    rw [hadd]
    exact F.add_mem ihx ihy
  | smul a x _ ih =>
    rw [smul_pow]
    exact F.smul_mem (a^p) ih

end RankCriteria.FrobeniusSpan

end
