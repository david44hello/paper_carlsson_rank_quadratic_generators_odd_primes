-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ShortQuotient

open Module

variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
variable {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k V] [FiniteDimensional k M]

theorem bound (J : Ideal R) (x : J)
    (hx : LinearMap.range (x.val • (1 : End R V)) = J • (⊤ : Submodule R V))
    (hn : IsNilpotent x.val)
    (ρ : V →ₗ[k] M) (hr : Function.Surjective ρ)
    (X : End k M) (hX : ∀ v, X (ρ v) = ρ (x.val • v)) :
    IsNilpotent X ∧ finrank k (LinearMap.ker X) ≤
      finrank k (V ⧸ (J • (⊤ : Submodule R V))) := by
  constructor
  · obtain ⟨n, hn'⟩ := hn
    have hpow (i : ℕ) (v : V) : (X ^ i) (ρ v) = ρ (x.val ^ i • v) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ' X, Module.End.mul_apply, ih, hX, pow_succ' x.val, mul_smul]
    refine ⟨n, ?_⟩
    apply LinearMap.ext
    intro m
    obtain ⟨v, rfl⟩ := hr m
    rw [hpow, hn', zero_smul, map_zero]
    <;> rfl
  · let S : Submodule R V := J • (⊤ : Submodule R V)
    let p : V →ₗ[k] (V ⧸ S) := S.mkQ.restrictScalars k
    let q : V →ₗ[k] (M ⧸ LinearMap.range X) := (LinearMap.range X).mkQ.comp ρ
    have hp : Function.Surjective p := S.mkQ_surjective
    have hq : Function.Surjective q := (LinearMap.range X).mkQ_surjective.comp hr
    have hker : LinearMap.ker p ≤ LinearMap.ker q := by
      intro v hv
      have hv' : v ∈ LinearMap.ker S.mkQ := by
        apply LinearMap.mem_ker.mpr
        exact LinearMap.mem_ker.mp hv
      rw [Submodule.ker_mkQ] at hv'
      change v ∈ J • (⊤ : Submodule R V) at hv'
      rw [← hx] at hv'
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv'
      have hw : ρ (x.val • w) ∈ LinearMap.ker (LinearMap.range X).mkQ := by
        rw [Submodule.ker_mkQ]
        exact LinearMap.mem_range.mpr ⟨ρ w, hX w⟩
      apply LinearMap.mem_ker.mpr
      exact LinearMap.mem_ker.mp hw
    have hmono := Submodule.finrank_mono hker
    have hpr : LinearMap.range p = ⊤ := LinearMap.range_eq_top.mpr hp
    have hqr : LinearMap.range q = ⊤ := LinearMap.range_eq_top.mpr hq
    have hpdim : finrank k (V ⧸ S) + finrank k (LinearMap.ker p) = finrank k V := by
      have h := LinearMap.finrank_range_add_finrank_ker p
      rw [hpr] at h
      simpa using h
    have hqdim : finrank k (M ⧸ LinearMap.range X) +
        finrank k (LinearMap.ker q) = finrank k V := by
      have h := LinearMap.finrank_range_add_finrank_ker q
      rw [hqr] at h
      simpa using h
    have hXdim := LinearMap.finrank_range_add_finrank_ker X
    have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range X)
    change finrank k (LinearMap.ker X) ≤ finrank k (V ⧸ S)
    omega

end RankCriteria.ShortQuotient

end
