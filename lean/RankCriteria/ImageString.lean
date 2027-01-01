-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ImageString

open Module

variable {k T W : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W]

private theorem image_lt (f : T →ₗ[k] W) (x e : T) (hn : IsNilpotent x)
    (hx : ∀ t, f t = 0 → f (x*t) = 0)
    (a : ℕ) (h : ∃ t, f (x^a * (e*t)) ≠ 0) :
    LinearMap.range (f.comp (Algebra.lmul k T (x*e))) <
      LinearMap.range (f.comp (Algebra.lmul k T e)) := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨x * u, ?_⟩
    change f (e * (x * u)) = f (x * e * u)
    rw [mul_comm x e, mul_assoc]
  · intro he
    have hiter : ∀ n : ℕ, ∀ t : T, ∃ s : T, f (x^n * (e*s)) = f (e*t) := by
      intro n
      induction n with
      | zero =>
        intro t
        exact ⟨t, by simp⟩
      | succ n ih =>
        intro t
        have hmem : f (e*t) ∈ LinearMap.range (f.comp (Algebra.lmul k T e)) :=
          ⟨t, rfl⟩
        obtain ⟨u, hu⟩ := he hmem
        change f (x * e * u) = f (e*t) at hu
        obtain ⟨s, hs⟩ := ih u
        have hz := hx (x^n * (e*s) - e*u) (by rw [map_sub, hs, sub_self])
        rw [mul_sub, map_sub, sub_eq_zero] at hz
        refine ⟨s, ?_⟩
        rw [pow_succ', mul_assoc, hz, ← mul_assoc x e u, hu]
    obtain ⟨N, hN⟩ := hn
    obtain ⟨t, ht⟩ := h
    obtain ⟨s, hs⟩ := hiter N (x^a * t)
    apply ht
    rw [mul_left_comm (x^a) e t, ← hs, hN, zero_mul, map_zero]

private theorem strict_finrank {p q : Submodule k W} [FiniteDimensional k q]
    (h : p < q) : finrank k p < finrank k q := by
  exact lt_of_not_ge fun hle =>
    h.ne (Submodule.eq_of_le_of_finrank_le h.le hle)

theorem length (f : T →ₗ[k] W) (x e : T) (hn : IsNilpotent x)
    (hx : ∀ t, f t = 0 → f (x*t) = 0)
    (a : ℕ) (h : ∃ t, f (x^a * (e*t)) ≠ 0) :
    a+1 ≤ finrank k (LinearMap.range (f.comp (Algebra.lmul k T e))) := by
  induction a generalizing e with
  | zero =>
    have hlt := strict_finrank (image_lt f x e hn hx 0 h)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
  | succ a ih =>
    have hlt := strict_finrank (image_lt f x e hn hx (a+1) h)
    refine Nat.succ_le_of_lt (lt_of_le_of_lt (ih (x*e) ?_) hlt)
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    simpa only [pow_succ, mul_assoc] using ht

end RankCriteria.ImageString

end
