-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpPencil

@[expose] public section
noncomputable section

namespace RankCriteria.SharpForms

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

omit [FiniteDimensional k D] [Infinite k] in
theorem kills {E : Submodule k (Dual k D)} {y : D} (hy : y ∈ E.dualCoannihilator)
    {f : Dual k D} (hf : f ∈ E) : f y = 0 := by
  change E.subtype.flip y = 0 at hy
  exact LinearMap.congr_fun hy (⟨f,hf⟩ : E)

omit [FiniteDimensional k D] [Infinite k] in
theorem skew (Q : D →ₗ[k] Dual k D) (hq : ∀ z, Q z z = 0) (a b : D) :
    Q a b = - Q b a := by
  have h := hq (a+b)
  simp only [map_add,LinearMap.add_apply,hq,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

include hs hp hmax in
theorem zero (Q : D →ₗ[k] Dual k D) (hq : Q ∈ S) (hu : Q u = 0)
    (y : D) (hy : y ∈ (values S u).dualCoannihilator) : Q y = 0 := by
  apply LinearMap.ext
  intro w
  rw [hs Q hq]
  exact kills hy (SharpPencil.twice S A hp u hmax Q ((show S ≤ S ⊔ A from le_sup_left) hq) hu w).1

include hs ha hp hmax hP hl in
theorem minus (Q : D →ₗ[k] Dual k D) (hq : Q ∈ A)
    (y : D) (hy : y ∈ (values S u).dualCoannihilator) : Q y = -P (Q u) y := by
  have hu : Q u ∈ values S u := hp u ⟨Q,hq,rfl⟩
  have hb : Q - P (Q u) ∈ S ⊔ A :=
    by
      refine Submodule.mem_sup.mpr ⟨(-1:k) • P (Q u), S.smul_mem _ (hP _),Q,hq,?_⟩
      ext a b
      simp [sub_eq_add_neg,add_comm]
  have hz : (Q - P (Q u)) u = 0 := by rw [LinearMap.sub_apply,hl _ hu,sub_self]
  ext w
  have he := kills hy (SharpPencil.twice S A hp u hmax _ hb hz w).1
  change Q w y - P (Q u) w y = 0 at he
  rw [skew Q (ha Q hq), sub_eq_zero.mp he, hs _ (hP _)]
  rfl

include hs ha hp hmax hP hl in
theorem maps (h2 : (2:k) ≠ 0) (Q : D →ₗ[k] Dual k D) (hq : Q ∈ A)
    (y : D) (hy : y ∈ (values S u).dualCoannihilator) :
    P (Q u) y ∈ values S u ⊓ LinearMap.ker (Dual.eval k D u) := by
  have hu : Q u ∈ values S u := hp u ⟨Q,hq,rfl⟩
  have hb : Q - P (Q u) ∈ S ⊔ A :=
    by
      refine Submodule.mem_sup.mpr ⟨(-1:k) • P (Q u), S.smul_mem _ (hP _),Q,hq,?_⟩
      ext a b
      simp [sub_eq_add_neg,add_comm]
  have hz : (Q - P (Q u)) u = 0 := by rw [LinearMap.sub_apply,hl _ hu,sub_self]
  constructor
  · have h := (SharpPencil.twice S A hp u hmax _ hb hz y).1
    rw [LinearMap.sub_apply,minus S A hs ha hp u hmax P hP hl Q hq y hy,
      show -P (Q u) y - P (Q u) y = -((2:k) • P (Q u) y) by rw [two_smul]; abel] at h
    exact (Submodule.smul_mem_iff _ h2).mp ((values S u).neg_mem_iff.mp h)
  · change P (Q u) y u = 0
    rw [hs _ (hP _),hl _ hu]
    exact kills hy hu

end RankCriteria.SharpForms

end
