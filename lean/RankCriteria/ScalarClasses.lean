-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.FiniteTests
public import RankCriteria.CycleTests

@[expose] public section
noncomputable section

namespace RankCriteria.ScalarClasses

open Module

open FiniteTests
variable {p : ℕ} [Fact p.Prime] {R C : Type*}
    [CommRing R] [Algebra (ZMod p) R] [AddCommGroup C] [Module (ZMod p) C]
    [Module R C] [IsScalarTower (ZMod p) R C]
variable {k V : Type*} [Field k] [Algebra (ZMod p) k] [AddCommGroup V] [Module k V]

theorem extension {I Γ : Type*} [Fintype I] (J : Ideal R) (bd : End R C)
    (s : ℕ) (e : Γ → C) (deg : Γ → ℕ) (n : ℕ)
    (z : I → C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (hq : ∀ B : C →ₗ[ZMod p] k, q (B.comp (bd.restrictScalars (ZMod p))) = 0) :
    (fixed k J bd s e deg n).map q =
      Submodule.span k ((fun u => q (embed k u)) '' (fixed (p := p) (ZMod p) J bd s e deg n :
        Set (C →ₗ[ZMod p] ZMod p))) := by
  have extend (u : C →ₗ[ZMod p] ZMod p) (hu : u ∈ fixed (p := p) (ZMod p) J bd s e deg n) :
      embed k u ∈ fixed k J bd s e deg n :=
    ⟨⟨fun c => by simp [embed,hu.1.1 c],fun r hr c => by simp [embed,hu.1.2 r hr c]⟩,
      fun x hx r => by simp [embed,hu.2 x hx r]⟩
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    refine FiniteTests.descend z q (fixed k J bd s e deg n) _ ?_ extend f hf ?_
    · intro a ha b hb
      exact CycleTests.detect z _ hh q hq a b ha.1.1 hb.1.1
    · intro ℓ
      exact ⟨⟨fun c => by simp [hf.1.1 c],fun r hr c => by simp [hf.1.2 r hr c]⟩,
        fun x hx r => by simp [hf.2 x hx r]⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,extend u hu,rfl⟩

end RankCriteria.ScalarClasses

end
