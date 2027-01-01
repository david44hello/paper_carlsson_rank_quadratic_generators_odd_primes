-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.StringTheorem
public import RankCriteria.StringMaximum
public import RankCriteria.MixedTrace
public import RankCriteria.MixedUnit

@[expose] public section
noncomputable section

namespace RankCriteria.TopAction

open Module

variable {k T L : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L] [Infinite k]

theorem bound (p : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial T]
    (X : L →ₗ[k] End k T) (hc : ∀ u v, Commute (X u) (X v))
    (A : Submodule k (L →ₗ[k] L →ₗ[k] k)) (R : Submodule k L)
    (hR : ∀ v, v ∈ R ↔ ∀ η ∈ A, ∀ u, η v u = 0)
    (hmix : ∀ v u, (∃ η ∈ A, η v u ≠ 0) →
      ∃ (K H z : End k T) (c : k), c ≠ 0 ∧ Commute (X v) z ∧ Commute (X u) z ∧
        IsNilpotent z ∧ X v*K - K*X v - (X u*H - H*X u) = c • (1 : End k T) + z)
    (j : ℕ) (hj : 0 < j) (hd : j*p ≤ finrank k (L ⧸ R)) :
    p ∣ finrank k T ∧
    ((∀ u, X u ^ (p-1) = 0) →
      (j+1)*p ≤ finrank k T ∧
      ∀ F : Submodule k (End k T), F ≤ R.map X →
        (finrank k (L ⧸ R) : ℝ) + 2 * Real.sqrt (finrank k F) ≤ finrank k T) := by
  have hsum (v u) (h : ∃ η ∈ A, η v u ≠ 0) (P Q : Submodule k T) (hPQ : IsCompl P Q)
      (hpv : P ≤ P.comap (X v)) (hqv : Q ≤ Q.comap (X v))
      (hpu : P ≤ P.comap (X u)) (hqu : Q ≤ Q.comap (X u)) : p ∣ finrank k P := by
    obtain ⟨K,H,z,c,hc',hx,hy,hn,he⟩ := hmix v u h
    obtain ⟨K',H',he'⟩ := MixedUnit.normalize _ _ K H z c hc' hx hy hn he
    exact MixedTrace.summand p _ _ K' H' he' P Q hPQ hpv hqv hpu hqu
  have hv : ∃ v, v ∉ R := by
    by_contra! h
    have he : R = ⊤ := top_unique (fun v _ => h v)
    have hh := R.finrank_quotient_add_finrank
    rw [he,finrank_top] at hh
    rw [he] at hd
    have hpos := Nat.mul_pos hj (Fact.out : p.Prime).pos
    omega
  obtain ⟨v,hv⟩ := hv
  rw [hR] at hv
  push Not at hv
  obtain ⟨η,hη,u,hu⟩ := hv
  have hdiv : p ∣ finrank k T := by
    simpa using hsum v u ⟨η,hη,hu⟩ ⊤ ⊥ isCompl_top_bot (by simp) bot_le (by simp) bot_le
  refine ⟨hdiv,?_⟩
  intro hn
  obtain ⟨m,hp,hmax,hex⟩ := StringMaximum.attain X p hn
  obtain ⟨hker,hb,hs⟩ := StringTheorem.bounds X hc A R hR p m hp hmax hsum hex
  constructor
  · obtain ⟨r,hr⟩ := hdiv
    have hlt : j*p < r*p := by rw [Nat.mul_comm r,← hr]; omega
    rw [hr,Nat.mul_comm p r]
    have hle : j+1 ≤ r := lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
    exact Nat.mul_le_mul_right p hle
  · intro F hF
    by_cases h : F = ⊥
    · rw [h]
      simp
      exact_mod_cast (show finrank k (L ⧸ R) ≤ finrank k T by omega)
    have hFX : F ≤ LinearMap.range X := by
      intro y hy
      obtain ⟨x,_,he⟩ := hF hy
      exact ⟨x,he⟩
    apply hs F hFX h
    obtain ⟨w,hw⟩ := hex
    have ht : ∃ t, (X w ^ m) t ≠ 0 := by
      by_contra! h
      exact hw (LinearMap.ext h)
    obtain ⟨t,ht⟩ := ht
    have hφ : ∃ φ : Dual k T, φ ((X w ^ m) t) ≠ 0 := by
      by_contra! h
      apply ht
      apply (Module.evalEquiv k T).injective
      apply LinearMap.ext
      intro φ
      change φ ((X w ^ m) t) = φ 0
      rw [h,map_zero]
    obtain ⟨φ,hφ⟩ := hφ
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hF hx
    have he : X (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    have hx' : x-y ∈ R := hker t φ ⟨w,hφ⟩ (by rw [LinearMap.mem_ker,LinearMap.comp_apply,he,map_zero])
    exact (sub_add_cancel x y) ▸ R.add_mem hx' hy

end RankCriteria.TopAction

end
