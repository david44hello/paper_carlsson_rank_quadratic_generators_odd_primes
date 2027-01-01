-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.DiagonalChange
public import RankCriteria.Rotation

@[expose] public section
noncomputable section

namespace RankCriteria.VerticalPair

open Module

open Rotation DiagonalChange
variable {k X D : Type*} [Field k] [Fintype X] [AddCommGroup D] [Module k D]

theorem adjoint (p a : ℕ) (τ : Equiv.Perm X) (R : End k D) (W : D →ₗ[k] (X → k))
    (hW : ∀ v x, W (R v) (τ x) = W v x) (j : ℕ) (v : D) (r : X → k) :
    (∑ x, differential k p a τ j r x * W v x) =
      ∑ x, r x * W (changed p a R j v) x := by
  let P : End k (X → k) → End k D → Prop := fun A B =>
    ∀ (u : D) (f : X → k),
      (∑ x, A f x * W u x) = ∑ x, f x * W (B u) x
  have hid : P 1 1 := by
    intro u f
    rfl
  have hpull : P (pull k τ) R := by
    intro u f
    refine Fintype.sum_equiv τ
      (fun x => pull k τ f x * W u x)
      (fun x => f x * W (R u) x) ?_
    intro x
    change f (τ x) * W u x = f (τ x) * W (R u) (τ x)
    rw [hW u x]
  have hadd {A A' : End k (X → k)} {B B' : End k D}
      (h : P A B) (h' : P A' B') : P (A + A') (B + B') := by
    intro u f
    simp only [LinearMap.add_apply, Pi.add_apply, map_add, add_mul, mul_add,
      Finset.sum_add_distrib, h u f, h' u f]
  have hsub {A A' : End k (X → k)} {B B' : End k D}
      (h : P A B) (h' : P A' B') : P (A - A') (B - B') := by
    intro u f
    simp only [LinearMap.sub_apply, Pi.sub_apply, map_sub, sub_mul, mul_sub,
      Finset.sum_sub_distrib, h u f, h' u f]
  have hsmul {A : End k (X → k)} {B : End k D}
      (c : k) (h : P A B) : P (c • A) (c • B) := by
    intro u f
    simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    calc
      _ = c * (∑ x, A f x * W u x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      _ = c * (∑ x, f x * W (B u) x) := by rw [h u f]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  have hpow {A : End k (X → k)} {B : End k D}
      (h : P A B) (n : ℕ) : P (A ^ n) (B ^ n) := by
    induction n with
    | zero =>
      simpa only [pow_zero] using hid
    | succ n ih =>
      rw [pow_succ A, pow_succ' B]
      intro u f
      change (∑ x, (A ^ n) (A f) x * W u x) =
        ∑ x, f x * W (B ((B ^ n) u)) x
      exact (ih u (A f)).trans (h ((B ^ n) u) f)
  have hsum (F : ℕ → End k (X → k)) (G : ℕ → End k D)
      (n : ℕ) (h : ∀ i, P (F i) (G i)) :
      P (∑ i ∈ Finset.range n, F i) (∑ i ∈ Finset.range n, G i) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      intro u f
      simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact hadd ih (h n)
  suffices h : P (differential k p a τ j) (changed p a R j) from h v r
  by_cases hj : Even j
  · simp only [differential, changed, if_pos hj, average]
    apply hsmul
    apply hsum
    intro t
    apply hsmul
    exact hsub (hpow hpull (a ^ t)) hid
  · simp only [differential, changed, if_neg hj]
    exact hpow (hsub hpull hid) (p - 1)

end RankCriteria.VerticalPair

end
