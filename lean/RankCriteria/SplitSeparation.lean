-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SplitSeparation

open Module

variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]

private lemma nilpotent_inverse (x t : T) (hx : IsNilpotent x) :
    ∃ c : T, c * (1 - x * t) = 1 := by
  obtain ⟨n, hn⟩ := hx
  have aux : ∀ m : ℕ, ∃ c : T, c * (1 - x * t) = 1 - (x * t) ^ m := by
    intro m
    induction m with
    | zero =>
      exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + (x * t) ^ m, ?_⟩
      rw [add_mul, hc, pow_succ]
      ring
  obtain ⟨c, hc⟩ := aux n
  have hz : (x * t) ^ n = 0 := by
    rw [mul_pow, hn, zero_mul]
  exact ⟨c, by simpa only [hz, sub_zero] using hc⟩

theorem correct (S : Submodule k T) (x : T) (hx : IsNilpotent x) (hs : ∀ v ∈ S, x*v ∈ S)
    (e : ι → T) (he : ∀ i, e i * e i = e i) (hd : ∀ i j, i ≠ j → e i * e j = 0)
    (hproj : ∀ u : T, ∃ v ∈ S, ∀ i, e i * v = e i * u)
    (g u z : T) (hgs : g ∈ S) (hg : ∀ i, e i * g = e i * (x*z))
    (hrest : ∃ w, (1 - ∑ i, e i) * (u*g - 1) = x*w) :
    ∃ a ∈ S, ∃ b : T, (∀ i, e i * a = 0) ∧ b*a + ∑ i, e i = 1 := by
  obtain ⟨v, hvs, hv⟩ := hproj z
  obtain ⟨w, hw⟩ := hrest
  let a := g - x * v
  let p := ∑ i, e i
  have has : a ∈ S := S.sub_mem hgs (hs v hvs)
  have ha : ∀ i, e i * a = 0 := by
    intro i
    change e i * (g - x * v) = 0
    rw [mul_sub, hg i, mul_left_comm (e i) x z,
      mul_left_comm (e i) x v, hv i, sub_self]
  have hpa : p * a = 0 := by
    change (∑ i, e i) * a = 0
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => ha i
  change (1 - p) * (u * g - 1) = x * w at hw
  have hfix : (1 - p) * (u * a) = u * a := by
    rw [sub_mul, one_mul, mul_left_comm p u a, hpa, mul_zero, sub_zero]
  let t := (1 - p) * u * v - w
  have hmain : u * a = (1 - p) - x * t := by
    calc
      u * a = (1 - p) * (u * a) := hfix.symm
      _ = (1 - p) * (u * g - 1) + (1 - p) -
          x * ((1 - p) * u * v) := by
            dsimp only [a]
            ring
      _ = (1 - p) - x * t := by
            rw [hw]
            dsimp only [t]
            ring
  have hp : p * (1 - p) = 0 := by
    have heq : p * p = p := by
      unfold p
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact he i
      · intro j _ hj
        exact hd i j hj.symm
      · exact fun hn => (hn hi).elim
    rw [mul_sub, mul_one, heq, sub_self]
  have hpp : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, one_mul, hp, sub_zero]
  have hfac : u * a = (1 - p) * (1 - x * t) := by
    calc
      u * a = (1 - p) * (u * a) := hfix.symm
      _ = (1 - p) * (1 - x * t) := by
        rw [hmain, mul_sub (1 - p) (1 - p) (x * t), hpp]
        ring
  obtain ⟨c, hc⟩ := nilpotent_inverse x t hx
  refine ⟨a, has, c * u, ha, ?_⟩
  change c * u * a + p = 1
  rw [mul_assoc c u a, hfac, mul_left_comm c (1 - p) (1 - x * t),
    hc, mul_one, sub_add_cancel]

end RankCriteria.SplitSeparation

end
