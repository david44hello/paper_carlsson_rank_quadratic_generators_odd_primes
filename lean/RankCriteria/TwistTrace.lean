-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.PairAction

@[expose] public section
noncomputable section

namespace RankCriteria.TwistTrace

open Module

open PairAction
variable {k A C : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Fintype A] [DecidableEq A]

theorem compose (t u : Matrix A A k) (f g : End k C) :
    twist t f * twist u g = twist (t*u) (g*f) := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro c
  change t.mulVec (u.mulVec (v (g (f c)))) =
    (t * u).mulVec (v (g (f c)))
  rw [Matrix.mulVec_mulVec]

private theorem twist_one_apply (f : End k C) (v : C →ₗ[k] (A → k)) (c : C) :
    twist (1 : Matrix A A k) f v c = v (f c) := by
  change (1 : Matrix A A k).mulVec (v (f c)) = v (f c)
  rw [Matrix.one_mulVec]

private theorem twist_one :
    twist (1 : Matrix A A k) (1 : End k C) = 1 := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro c
  exact twist_one_apply (1 : End k C) v c

private theorem twist_pow (t : Matrix A A k) (f : End k C) (n : ℕ) :
    twist t f ^ n = twist (t ^ n) (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    exact twist_one.symm
  | succ n ih =>
    rw [pow_succ, ih, compose, pow_succ t, pow_succ' f]

theorem trace (p : ℕ) (t : Matrix A A k) (ht : t^p = 1)
    (f P : End k C) (h : (∑ j ∈ Finset.range p, f^(p-j) * P * f^j) = 1) :
    let M := twist t f
    let Q := twist (1 : Matrix A A k) P * M
    (∑ j ∈ Finset.range p, M^j * Q * M^(p-1-j)) = 1 := by
  dsimp only
  calc
    _ = ∑ j ∈ Finset.range p,
        twist (1 : Matrix A A k) (f^(p-j) * P * f^j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < p := Finset.mem_range.mp hj
      have hT : t ^ j * (1 * t) * t ^ (p - 1 - j) = 1 := by
        rw [one_mul, ← pow_succ, ← pow_add,
          show j + 1 + (p - 1 - j) = p by omega, ht]
      have hF : f ^ (p - 1 - j) * (f * P * f ^ j) =
          f ^ (p - j) * P * f ^ j := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ,
          show p - 1 - j + 1 = p - j by omega]
      rw [twist_pow, twist_pow, compose, compose, compose, hT, hF]
    _ = 1 := by
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro c
      have hc := congrArg (fun g : End k C => v (g c)) h
      simp only [LinearMap.sum_apply, map_sum, twist_one_apply] at hc ⊢
      exact hc

theorem order (p : ℕ) (t : Matrix A A k) (f : End k C)
    (ht : t^p = 1) (hf : f^p = 1) :
    twist t f ^ p = 1 := by
  rw [twist_pow, ht, hf, twist_one]

end RankCriteria.TwistTrace

end
