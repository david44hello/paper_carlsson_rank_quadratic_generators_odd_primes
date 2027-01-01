-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitPrimitive

open Module

variable {k X A : Type*} [Field k] [Fintype X]

private lemma sum_shift (u : ℕ → k) (n : ℕ) :
    (∑ j ∈ Finset.range n, u (j + 1)) + u 0 =
      (∑ j ∈ Finset.range n, u j) + u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_right_comm, ih]

theorem difference (p : ℕ) (τ : Equiv.Perm X) (ht : τ ^ p = 1)
    (pureRow : A → X) (hfix : ∀ a, τ (pureRow a) = pureRow a)
    (m : X → k) (hm : ∀ x, x ∉ Set.range pureRow → (∑ j ∈ Finset.range p, m ((τ^j) x)) = 1)
    (f : X → k) (hf : ∀ a, f (pureRow a) = 0)
    (hz : ∀ x, (∑ j ∈ Finset.range p, f ((τ^j) x)) = 0) :
    ∃ g : X → k, ∀ x, g (τ x) - g x = f x := by
  let s : X → ℕ → k := fun x j =>
    ∑ i ∈ Finset.range j, f ((τ ^ i) x)
  let w : X → ℕ → k := fun x j =>
    m ((τ ^ j) x) * s x j
  let g : X → k := fun x =>
    -(∑ j ∈ Finset.range p, w x j)
  refine ⟨g, ?_⟩
  intro x
  by_cases hx : x ∈ Set.range pureRow
  · obtain ⟨a, rfl⟩ := hx
    rw [hfix a, sub_self, hf a]
  have hpow (j : ℕ) : (τ ^ j) (τ x) = (τ ^ (j + 1)) x := by
    rw [pow_succ] <;> rfl
  have hs (j : ℕ) : s (τ x) j = s x (j + 1) - f x := by
    apply eq_sub_iff_add_eq.mpr
    unfold s
    simp only [hpow, Finset.sum_range_succ]
    have h := sum_shift (fun i => f ((τ ^ i) x)) j
    simp only [pow_zero] at h
    exact h
  have hw (j : ℕ) :
      w (τ x) j = w x (j + 1) - m ((τ ^ (j + 1)) x) * f x := by
    unfold w
    rw [hs j, hpow j, mul_sub]
  have hwSum :
      (∑ j ∈ Finset.range p, w x (j + 1)) =
        ∑ j ∈ Finset.range p, w x j := by
    have h0 : w x 0 = 0 := by
      simp [w, s]
    have hp : w x p = 0 := by
      have h : s x p = 0 := hz x
      unfold w
      rw [h, mul_zero]
    simpa only [h0, hp, add_zero] using sum_shift (w x) p
  have hmSum :
      (∑ j ∈ Finset.range p, m ((τ ^ (j + 1)) x)) = 1 := by
    have h := sum_shift (fun j => m ((τ ^ j) x)) p
    simp only [pow_zero, ht] at h
    exact (add_right_cancel h).trans (hm x hx)
  have hsum :
      (∑ j ∈ Finset.range p, w (τ x) j) =
        (∑ j ∈ Finset.range p, w x j) - f x := by
    simp only [hw]
    rw [Finset.sum_sub_distrib, hwSum, ← Finset.sum_mul, hmSum, one_mul]
  unfold g
  rw [hsum]
  ring

end RankCriteria.OrbitPrimitive

end
