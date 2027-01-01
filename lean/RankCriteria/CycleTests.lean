-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CycleTests

open Module

variable {p : ℕ} [Fact p.Prime] {k C V : Type*} [Field k] [Algebra (ZMod p) k]
    [AddCommGroup C] [Module (ZMod p) C] [AddCommGroup V] [Module k V]

private lemma factor_bd (bd : End (ZMod p) C) (u : C →ₗ[ZMod p] k)
    (hu : LinearMap.ker bd ≤ LinearMap.ker u) :
    ∃ B : C →ₗ[ZMod p] k, B.comp bd = u := by
  classical
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range bd)
  have hex : ∀ x : C, ∃ y : C, x - bd y ∈ D := by
    intro x
    have hx : x ∈ LinearMap.range bd ⊔ D := by
      rw [hD.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨y, rfl⟩, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨y, ?_⟩
    rw [add_comm, add_sub_cancel_right]
    exact hd
  choose s hs using hex
  have heq (x y : C) (hy : x - bd y ∈ D) : u (s x) = u y := by
    have hm : bd (s x - y) ∈ LinearMap.range bd ⊓ D := by
      refine ⟨⟨s x - y, rfl⟩, ?_⟩
      rw [map_sub, show bd (s x) - bd y =
        (x - bd y) - (x - bd (s x)) by abel]
      exact D.sub_mem hy (hs x)
    have hz : bd (s x - y) = 0 := by
      simpa only [hD.inf_eq_bot, Submodule.mem_bot] using hm
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact LinearMap.mem_ker.mp (hu (LinearMap.mem_ker.mpr hz))
  let B : C →ₗ[ZMod p] k :=
    { toFun := fun x => u (s x)
      map_add' := by
        intro x y
        change u (s (x + y)) = u (s x) + u (s y)
        rw [← map_add]
        apply heq
        rw [map_add, show x + y - (bd (s x) + bd (s y)) =
          (x - bd (s x)) + (y - bd (s y)) by abel]
        exact D.add_mem (hs x) (hs y)
      map_smul' := by
        intro a x
        change u (s (a • x)) = a • u (s x)
        rw [← map_smul]
        apply heq
        rw [map_smul, ← smul_sub]
        exact D.smul_mem a (hs x) }
  refine ⟨B, ?_⟩
  apply LinearMap.ext
  intro x
  change u (s (bd x)) = u x
  apply heq
  rw [sub_self]
  exact D.zero_mem

/-- A finite spanning family modulo boundaries detects classes of
cocycles over every coefficient field. -/
theorem detect {I : Type*} (z : I → C) (bd : End (ZMod p) C)
    (hh : LinearMap.ker bd ≤ Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range bd)
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (hq : ∀ B : C →ₗ[ZMod p] k, q (B.comp bd) = 0)
    (f g : C →ₗ[ZMod p] k) (hf : ∀ c, f (bd c) = 0) (hg : ∀ c, g (bd c) = 0)
    (h : ∀ i, f (z i) = g (z i)) :
    q f = q g := by
  have hker : LinearMap.ker bd ≤ LinearMap.ker (f - g) := by
    refine hh.trans (sup_le (Submodule.span_le.mpr ?_) ?_)
    · rintro _ ⟨i, rfl⟩
      change f (z i) - g (z i) = 0
      exact sub_eq_zero.mpr (h i)
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hf c, hg c, sub_self]
  obtain ⟨B, hB⟩ := factor_bd bd (f - g) hker
  apply sub_eq_zero.mp
  rw [← map_sub, ← hB]
  exact hq B

end RankCriteria.CycleTests

end
