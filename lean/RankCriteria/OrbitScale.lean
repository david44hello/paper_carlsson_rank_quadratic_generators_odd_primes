-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Rotation
public import RankCriteria.CyclicGenerator
public import RankCriteria.CyclicSymmetry
public import RankCriteria.CyclicNorm

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitScale

open Module

open Rotation
variable {k X A : Type*} [Field k] [Fintype X]

private theorem power_pull (γ : Equiv.Perm X) (m : ℕ) (h : γ^m = 1) :
    pull k γ ^ m = 1 := by
  ext f x
  rw [power,h]
  rfl

theorem compatibility (p a : ℕ) [Fact p.Prime] [CharP k p] (hp : 2 ≤ p)
    (τ γ : Equiv.Perm X) (ht : τ^p = 1) (hg : γ^(p-1) = 1)
    (ha : (a:k) ≠ 0) (hpa : (a:k)^(p-1) = 1)
    (hcov : ∀ x, τ (γ x) = γ ((τ^a) x)) :
    (∀ n, symmetry k a γ n ^ (p-1) = 1) ∧
    (∀ n f, differential k p a τ n (symmetry k a γ (n+1) f) =
      symmetry k a γ n (differential k p a τ n f)) := by
  let R := pull k τ
  let G := pull k γ
  let z := average k p a τ
  have hG : G^(p-1) = 1 := power_pull γ _ hg
  have hR : R^p = 1 := power_pull τ _ ht
  have hnil : (R-1)^p = 0 := by
    have h : (R-1)^(p-1)*(R-1) = 0 := by
      rw [CyclicNorm.norm,geom_sum_mul,hR,sub_self]
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
  have he : G*R = R^a*G := by
    ext f x
    change f (τ (γ x)) = (pull k τ ^ a) (pull k γ f) x
    rw [power,hcov]
    rfl
  have hz : G*z = (a:k) • (z*G) := CyclicSymmetry.scale p R G hG a ha hpa he
  have hpow (m : ℕ) : G*z^m = (a:k)^m • (z^m*G) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ z,← mul_assoc,ih,smul_mul_assoc,mul_assoc,hz,mul_smul_comm,
        ← mul_assoc,smul_smul,pow_succ]
  obtain ⟨_,_,_,_,hN⟩ := CyclicGenerator.factor p R hnil a ha
  change z^(p-1) = _ at hN
  have hgn := hpow (p-1)
  rw [hN,hpa,one_smul] at hgn
  constructor
  · intro n
    rw [symmetry,smul_pow, ← pow_mul,Nat.mul_comm,pow_mul,hpa,one_pow,one_smul]
    exact hG
  · intro n f
    unfold differential symmetry
    by_cases h : Even n
    · rw [if_pos h]
      change z ((a:k)^((n+1+1)/2) • G f) = (a:k)^((n+1)/2) • G (z f)
      have e : (n+1+1)/2 = (n+1)/2 + 1 := by obtain ⟨r,rfl⟩ := h; omega
      have e' : G (z f) = (a:k) • z (G f) := LinearMap.congr_fun hz f
      rw [map_smul,e,e',smul_smul,pow_succ]
    · rw [if_neg h]
      have e : (n+1+1)/2 = (n+1)/2 := by simp only [Nat.even_iff] at h; omega
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,e]
      exact congrArg (fun y => (a:k)^((n+1)/2) • y) (LinearMap.congr_fun hgn.symm f)

end RankCriteria.OrbitScale

end
