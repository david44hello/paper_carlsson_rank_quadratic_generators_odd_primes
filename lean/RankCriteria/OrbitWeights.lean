-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Rotation
public import RankCriteria.CyclicNorm
public import RankCriteria.EndpointBasis

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitWeights

open Module

open Rotation EndpointBasis CyclicData
variable {k X A : Type*} [Field k] [Fintype X]
variable {ι : Type*}

private theorem stable (τ : Equiv.Perm X) (H : X → ι → ℕ) (ht : ∀ x, H (τ x) = H x)
    (x : X) (j : ℕ) : H ((τ^j) x) = H x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,ht,ih]

theorem preserves (p a : ℕ) [Fact p.Prime] [CharP k p]
    (τ : Equiv.Perm X) (H : X → ι → ℕ) (ht : ∀ x, H (τ x) = H x)
    (n : ℕ) (f : X → k) (x : X) (hf : ∀ y, H y = H x → f y = 0) :
    differential k p a τ n f x = 0 := by
  have h (j : ℕ) := hf _ (stable τ H ht x j)
  unfold differential
  split
  · simp only [average,LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,Finset.sum_apply,
      LinearMap.sub_apply,Pi.sub_apply,power,h,Module.End.one_apply,hf x rfl,
      sub_zero,smul_zero,Finset.sum_const_zero]
  · rw [CyclicNorm.norm]
    simp only [LinearMap.sum_apply,Finset.sum_apply,power,h,Finset.sum_const_zero]

private theorem fixed (τ : Equiv.Perm X) (x : X) (ht : τ x = x) (j : ℕ) :
    (pull k τ ^ j) (atom k x) = atom k x := by
  have hx : (τ^j) x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,ht]
  funext y
  rw [power]
  have he : (τ^j) y = x ↔ y = x := by
    conv => lhs; rhs; rw [← hx]
    exact (τ^j).injective.eq_iff
  unfold atom
  by_cases h : y = x
  · rw [if_pos (he.mpr h), if_pos h]
  · rw [if_neg (mt he.mp h), if_neg h]

theorem kills (p a : ℕ) (hp : 2 ≤ p) (τ : Equiv.Perm X) (x : X) (ht : τ x = x) :
    differential k p a τ (2*(p-1)-2) (atom k x) = 0 := by
  have he : Even (2*(p-1)-2) := by rw [Nat.even_iff]; omega
  simp [differential,he,average,LinearMap.sum_apply,fixed τ x ht]

theorem invariant (p a : ℕ) (hp : 2 ≤ p) (hpa : (a:k)^(p-1) = 1)
    (γ : Equiv.Perm X) (x : X) (hg : γ x = x) :
    symmetry k a γ (2*(p-1)-1) (atom k x) = atom k x ∧
      symmetry k a γ 0 (atom k x) = atom k x := by
  have hg' : pull k γ (atom k x) = atom k x := by
    simpa using (fixed (k := k) γ x hg 1)
  have he : (2*(p-1)-1+1)/2 = p-1 := by omega
  simp [symmetry,LinearMap.smul_apply,hg',he,hpa]

end RankCriteria.OrbitWeights

end
