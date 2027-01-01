-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpForms

@[expose] public section
noncomputable section

namespace RankCriteria.SharpCommute

open Module

open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]
variable [Infinite k]
variable (S A : Submodule k (D →ₗ[k] Dual k D))
    (hs : ∀ B ∈ S, ∀ x y, B x y = B y x)
    (ha : ∀ B ∈ A, ∀ x, B x x = 0)
    (hp : ∀ v, values A v ≤ values S v)
    (u : D) (hmax : ∀ v, finrank k (values S v) ≤ finrank k (values S u))
    (P : Dual k D →ₗ[k] D →ₗ[k] Dual k D)
    (hP : ∀ f, P f ∈ S) (hl : ∀ f ∈ values S u, P f u = f)
open SharpForms

include hs ha hp hmax hP hl in
theorem commute (h2 : (2:k) ≠ 0) (Q : D →ₗ[k] Dual k D) (hq : Q ∈ A)
    (y z : D) (hy : y ∈ (values S u).dualCoannihilator)
    (hz : z ∈ (values S u).dualCoannihilator) :
    P (P (Q u) z) y = P (P (Q u) y) z := by
  let B := Q - P (Q u)
  have hu : Q u ∈ values S u := hp u ⟨Q,hq,rfl⟩
  have hb : Q - P (Q u) ∈ S ⊔ A :=
    by
      refine Submodule.mem_sup.mpr ⟨(-1:k) • P (Q u), S.smul_mem _ (hP _),Q,hq,?_⟩
      ext a b
      simp [sub_eq_add_neg,add_comm]
  have h₀ : B u = 0 := by unfold B; rw [LinearMap.sub_apply,hl _ hu,sub_self]
  have twice (w) := SharpPencil.twice S A hp u hmax B hb h₀ w
  have orth (x w : D) (hx : x ∈ (values S u).dualCoannihilator) :
      P (B w) w x = 0 :=
    kills hx ((twice w).2 _ (hP _) (hl _ (twice w).1))
  have cross (w x z : D) (hx : x ∈ (values S u).dualCoannihilator)
      (hz : z ∈ (values S u).dualCoannihilator) :
      (2:k) * P (P (Q u) z) x w = P (B w) z x := by
    have h := orth x (w+z) hx
    simp only [map_add,LinearMap.add_apply,orth x w hx,orth x z hx] at h
    have he : B z = -P (Q u) z - P (Q u) z := by
      unfold B
      rw [LinearMap.sub_apply,minus S A hs ha hp u hmax P hP hl Q hq z hz]
    rw [he,map_sub,map_neg,LinearMap.sub_apply,LinearMap.neg_apply,
      LinearMap.sub_apply,LinearMap.neg_apply, hs _ (hP _) w x] at h
    linear_combination -h
  ext w
  apply mul_left_cancel₀ h2
  rw [cross w y z hy hz,cross w z y hz hy, hs _ (hP _)]

include hs ha hp hmax hP hl in
theorem prescribed (h2 : (2:k) ≠ 0) (Q : D →ₗ[k] Dual k D) (hq : Q ∈ A)
    (y : D) (hy : y ∈ (values S u).dualCoannihilator) :
    ∃ f ∈ values S u ⊓ LinearMap.ker (Dual.eval k D u), f - P f y = Q u := by
  have hm := minus S A hs ha hp u hmax P hP hl Q hq y hy
  have hu : Q u ∈ values S u := hp u ⟨Q,hq,rfl⟩
  have hsub : Q u ∈ values S (u-y) := by
    have h₁ : Q (u-y) ∈ values S (u-y) := hp _ ⟨Q,hq,rfl⟩
    have h₂ : P (Q u) (u-y) ∈ values S (u-y) := ⟨_,hP _,rfl⟩
    apply (Submodule.smul_mem_iff _ h2).mp
    convert (values S (u-y)).add_mem h₁ h₂ using 1
    rw [map_sub,hm,map_sub,hl _ hu,two_smul]
    abel
  obtain ⟨T,hT,hTe⟩ := hsub
  change T (u-y) = Q u at hTe
  have hf : T u ∈ values S u := ⟨T,hT,rfl⟩
  refine ⟨T u,⟨hf,?_⟩,?_⟩
  · change T u u = 0
    have h : T (u-y) u = 0 := by rw [hTe,ha _ hq]
    rw [map_sub,LinearMap.sub_apply,hs T hT y u,kills hy hf,sub_zero] at h
    exact h
  · have hzero := SharpForms.zero S A hs hp u hmax (T - P (T u)) (by
      have hh : T - P (T u) = T + (-1:k) • P (T u) := by ext; simp [sub_eq_add_neg]
      rw [hh]
      exact S.add_mem hT (S.smul_mem _ (hP _)))
      (by rw [LinearMap.sub_apply, hl _ hf,sub_self]) y hy
    rw [LinearMap.sub_apply,sub_eq_zero] at hzero
    rw [← hzero,← map_sub,hTe]

end RankCriteria.SharpCommute

end
