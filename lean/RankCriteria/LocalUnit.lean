-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.LocalUnit

open Module

variable {k T : Type*} [Field k] [CommRing T] [Algebra k T]

private theorem one_sub_inverse_of_nilpotent (a : T) (ha : IsNilpotent a) :
    ∃ b : T, (1 - a) * b = 1 := by
  obtain ⟨n, hn⟩ := ha
  have h : ∀ m : ℕ, ∃ b : T, (1 - a) * b = 1 - a ^ m := by
    intro m
    induction m with
    | zero =>
      exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + a ^ m, ?_⟩
      rw [mul_add, hb, pow_succ]
      ring
  obtain ⟨b, hb⟩ := h n
  exact ⟨b, by rw [hb, hn, sub_zero]⟩

theorem inverse (ε : T →ₐ[k] k) (e : T) (he : e*e=e)
    (hn : ∀ t, ε t = 0 → IsNilpotent (e*t))
    (y : T) (hy : ε y ≠ 0) :
    ∃ z, e * (y*z-1) = 0 := by
  let r := ε y
  let t := algebraMap k T r - y
  let c := algebraMap k T (r⁻¹)
  have hr : r ≠ 0 := hy
  have ht : ε t = 0 := by
    simp [t, r]
  have hc : algebraMap k T r * c = 1 := by
    unfold c
    rw [← map_mul, mul_inv_cancel₀ hr, map_one]
  have ha : IsNilpotent (e * t * c) := by
    obtain ⟨n, hn'⟩ := hn t ht
    exact ⟨n, by rw [mul_pow, hn', zero_mul]⟩
  obtain ⟨b, hb⟩ := one_sub_inverse_of_nilpotent (e * t * c) ha
  have hu : (algebraMap k T r - e * t) * (c * b) = 1 := by
    rw [← mul_assoc, sub_mul, hc, hb]
  have heq : e * (algebraMap k T r - e * t) = e * y := by
    rw [mul_sub, ← mul_assoc e e t, he]
    unfold t
    ring
  refine ⟨c * b, ?_⟩
  rw [mul_sub, ← mul_assoc e y, ← heq, mul_assoc e, hu, sub_self]

end RankCriteria.LocalUnit

end
