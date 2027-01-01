-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.DualRange

open Module

variable {k D L : Type*} [Field k] [AddCommGroup D] [Module k D]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]

private lemma dual_dim (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    finrank K (Dual K V) = finrank K V := by
  simpa only [Fintype.card_fin] using
    (Module.finrank_eq_card_basis (Module.finBasis K V).dualBasis)

/-- A subspace of forms separating the chosen directions
realizes every functional on their parameter space. -/
theorem surjective (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (u : D) (ι : L →ₗ[k] D) (hd : ∀ v : L, v ≠ 0 → ∃ η ∈ A, η u (ι v) ≠ 0) :
    ∀ f : Dual k L, ∃ η ∈ A, ∀ v, η u (ι v) = f v := by
  let F : A →ₗ[k] Dual k L :=
    { toFun := fun η => (η.val u).comp ι
      map_add' := by
        intro η θ
        apply LinearMap.ext
        intro v
        rfl
      map_smul' := by
        intro c η
        apply LinearMap.ext
        intro v
        rfl }
  let W : Submodule k (Dual k L) := LinearMap.range F
  let E : L →ₗ[k] Dual k W :=
    { toFun := fun v =>
        { toFun := fun g => g.val v
          map_add' := by
            intro g h
            rfl
          map_smul' := by
            intro c g
            rfl }
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro g
        exact map_add g.val x y
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro g
        exact map_smul g.val c x }
  have hE : Function.Injective E := by
    intro x y h
    by_contra hne
    obtain ⟨η, hη, hηxy⟩ := hd (x - y) (sub_ne_zero.mpr hne)
    let a : A := ⟨η, hη⟩
    let g : W := ⟨F a, ⟨a, rfl⟩⟩
    have heq : g.val x = g.val y := DFunLike.congr_fun h g
    apply hηxy
    change g.val (x - y) = 0
    rw [map_sub, heq, sub_self]
  have hdim : finrank k L ≤ finrank k (Dual k W) :=
    LinearMap.finrank_le_finrank_of_injective hE
  rw [dual_dim k W] at hdim
  have hW : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le W)
    rw [dual_dim k L]
    exact hdim
  intro f
  have hf : f ∈ LinearMap.range F := by
    change f ∈ W
    rw [hW]
    exact Submodule.mem_top
  obtain ⟨η, hη⟩ := hf
  exact ⟨η.val, η.property, fun v => DFunLike.congr_fun hη v⟩

end RankCriteria.DualRange

end
