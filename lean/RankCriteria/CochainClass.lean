-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CochainClass

open Module

variable {p : ℕ} [Fact p.Prime] {R C V : Type*}
    [CommRing R] [Algebra (ZMod p) R] [AddCommGroup C] [Module (ZMod p) C]
    [Module R C] [IsScalarTower (ZMod p) R C] [AddCommGroup V] [Module (ZMod p) V]

theorem image {Γ : Type*} (e : Γ → C) (deg : Γ → ℕ) (s : ℕ)
    (J : Ideal R) (bd : End R C) (q : (C →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] V)
    (π : ℕ → End R C) (he : ∀ n x, deg x ≠ n → π n (e x) = 0)
    (hd : ∀ n c, π n (bd c) = bd (π (n+1) c))
    (hs : ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      ∃ S : Finset ℕ, q u = ∑ n ∈ S, q (u.comp ((π n).restrictScalars (ZMod p))))
    (P : End (ZMod p) V)
    (hP : ∀ n (u : C →ₗ[ZMod p] ZMod p), (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R → (∀ r ∈ J^(s+1), ∀ c, u (r • c) = 0) → P (q u) ∈ filtered J bd q s) :
    ∀ v ∈ filtered J bd q s, P v ∈ filtered J bd q s := by
  rintro _ ⟨u,hu,hw,rfl⟩
  obtain ⟨S,hS⟩ := hs u hu
  rw [hS,map_sum]
  apply Submodule.sum_mem
  intro n _
  refine hP n _ ?_ ?_ ?_
  · intro c
    change u (π n (bd c)) = 0
    rw [hd,hu]
  · intro x hx r
    change u (π n (r • e x)) = 0
    rw [map_smul,he n x hx,smul_zero,map_zero]
  · intro r hr c
    change u (π n (r • c)) = 0
    rw [map_smul,hw r hr]

end RankCriteria.CochainClass

end
