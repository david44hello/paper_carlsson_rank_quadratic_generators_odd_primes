-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicWidth

open Module

variable {k T C V : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup C] [Module k C] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Compare a cyclic quotient with the kernel on the whole component. -/
theorem width (x : End k T) (π : T →ₗ[k] C) (A : T →ₗ[k] V) (ha : Function.Injective A)
    (X : End k V) (hx : ∀ t, A (x t) = X (A t))
    (hp : ∀ t, π (x t) = 0) (S : Submodule k T) (U : Submodule k V)
    (hs : ∀ t ∈ S, x t ∈ S) (hu : ∀ t ∈ S, A t ∈ U) :
    finrank k (S.map π) ≤ finrank k ↥(U ⊓ LinearMap.ker X) := by
  let y : S →ₗ[k] S :=
    (x.comp S.subtype).codRestrict S (fun t => hs t.val t.property)
  let p : S →ₗ[k] C := π.comp S.subtype
  have hr : LinearMap.range p = S.map π := by
    apply SetLike.ext
    intro c
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hle : LinearMap.range y ≤ LinearMap.ker p := by
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    exact hp t.val
  have hk : finrank k (LinearMap.range p) ≤ finrank k (LinearMap.ker y) := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker p
    have h₂ := LinearMap.finrank_range_add_finrank_ker y
    have h₃ := Submodule.finrank_mono hle
    omega
  let B : LinearMap.ker y →ₗ[k] V :=
    (A.comp S.subtype).comp (LinearMap.ker y).subtype
  have hB : ∀ t : LinearMap.ker y, B t ∈ U ⊓ LinearMap.ker X := by
    intro t
    refine ⟨hu t.val.val t.val.property, ?_⟩
    change X (A t.val.val) = 0
    have ht : y t.val = 0 := LinearMap.mem_ker.mp t.property
    have ht' : x t.val.val = 0 :=
      congrArg (fun s : S => s.val) ht
    rw [← hx, ht', map_zero]
  let F : LinearMap.ker y →ₗ[k] ↥(U ⊓ LinearMap.ker X) :=
    B.codRestrict (U ⊓ LinearMap.ker X) hB
  have hF : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply ha
    exact congrArg (fun w : ↥(U ⊓ LinearMap.ker X) => w.val) hab
  rw [← hr]
  exact hk.trans (LinearMap.finrank_le_finrank_of_injective hF)

end RankCriteria.CyclicWidth

end
