-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Planes

@[expose] public section
noncomputable section

namespace RankCriteria.PlaneImage

open Module

open Planes
variable {k R T : Type*} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]

theorem width_of_image (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R]
    [Module k T] [IsScalarTower k R T] [FiniteDimensional k T]
    (I : Ideal R) (i j : ℕ)
    (F : ↥(I^i) →ₗ[k] ↥(I^j) →ₗ[k] End k T)
    (hF : ∀ x y t, F x y t = (x.val * y.val) • t) :
    width F = finrank k ↥(I^(i+j)) := by
  let ρ : R →ₗ[k] End k T :=
    { toFun := fun a =>
        { toFun := fun t => a • t
          map_add' := fun t u => smul_add a t u
          map_smul' := by
            intro c t
            change a • (c • t) = c • (a • t)
            have hc (v : T) : (c • (1 : R)) • v = c • v := by
              rw [smul_assoc, one_smul]
            rw [← hc t, ← hc (a • t), ← mul_smul, mul_comm, mul_smul] }
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro t
        exact add_smul a b t
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro t
        exact smul_assoc c a t }
  have hρ : Function.Injective ρ := by
    intro a b hab
    exact FaithfulSMul.eq_of_smul_eq_smul (fun t : T =>
      show a • t = b • t from congrArg (fun f : End k T => f t) hab)
  have hmul (x : ↥(I^i)) (y : ↥(I^j)) :
      F x y = ρ (x.val * y.val) := by
    apply LinearMap.ext
    intro t
    exact hF x y t
  let J : Submodule k R := (I^(i+j)).restrictScalars k
  have hplane : plane F = J.map ρ := by
    apply le_antisymm
    · unfold plane
      refine Submodule.span_le.mpr ?_
      rintro z ⟨x, y, rfl⟩
      refine Submodule.mem_map.mpr ⟨x.val * y.val, ?_, (hmul x y).symm⟩
      change x.val * y.val ∈ I^(i+j)
      rw [pow_add]
      exact Ideal.mul_mem_mul x.property y.property
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hz
      change r ∈ I^(i+j) at hr
      rw [pow_add] at hr
      refine Submodule.mul_induction_on hr ?_ ?_
      · intro a ha b hb
        unfold plane
        exact Submodule.subset_span
          ⟨⟨a, ha⟩, ⟨b, hb⟩, hmul ⟨a, ha⟩ ⟨b, hb⟩⟩
      · intro a b ha hb
        rw [map_add]
        exact (plane F).add_mem ha hb
  unfold width
  rw [hplane]
  exact (J.equivMapOfInjective ρ hρ).symm.finrank_eq

end RankCriteria.PlaneImage

end
