-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LayerDimensions
public import RankCriteria.Planes

@[expose] public section
noncomputable section

namespace RankCriteria.ProductSide

open Module

open Planes LayerDimensions
variable {k R T : Type*} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]

theorem upper (I : Ideal R) (i j w : ℕ) (hz : I^(i+j+w) = ⊥)
    (F : ↥(I^i) →ₗ[k] ↥(I^j) →ₗ[k] End k T)
    (hF : ∀ x y t, F x y t = (x.val * y.val) • t) :
    width (side F) ≤
      finrank k (radical k I (⊤ : Submodule R T) i) -
      finrank k (radical k I (⊤ : Submodule R T) (i+w)) := by
  let U := radical k I (⊤ : Submodule R T) i
  let V := radical k I (⊤ : Submodule R T) (i+w)
  have hle : (I ^ (i+w)) • (⊤ : Submodule R T) ≤
      (I ^ i) • (⊤ : Submodule R T) := by
    rw [pow_add, mul_smul]
    refine Submodule.smul_le.mpr ?_
    intro a ha t _
    exact Submodule.smul_mem_smul ha (show t ∈ (⊤ : Submodule R T) by simp)
  have hVU : V ≤ U := by
    intro t ht
    exact hle ht
  have hkill : (I ^ j) • ((I ^ (i+w)) • (⊤ : Submodule R T)) ≤ ⊥ := by
    rw [← mul_smul, ← pow_add, show j + (i+w) = i+j+w by omega, hz]
    refine Submodule.smul_le.mpr ?_
    intro a ha t _
    have ha0 : a = 0 := by simpa using ha
    simp [ha0]
  let g : U →ₗ[k] (↥(I^j) →ₗ[k] T) :=
    { toFun := fun t =>
        { toFun := fun y => y.val • t.val
          map_add' := by
            intro a b
            change (a.val + b.val) • t.val = a.val • t.val + b.val • t.val
            exact add_smul _ _ _
          map_smul' := by
            intro c a
            change (c • a.val) • t.val = c • (a.val • t.val)
            exact smul_assoc c a.val t.val }
      map_add' := by
        intro t u
        apply LinearMap.ext
        intro y
        change y.val • (t.val + u.val) = y.val • t.val + y.val • u.val
        exact smul_add _ _ _
      map_smul' := by
        intro c t
        apply LinearMap.ext
        intro y
        change y.val • (c • t.val) = c • (y.val • t.val)
        exact smul_comm y.val c t.val }
  have hplane : plane (side F) ≤ LinearMap.range g := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, t, rfl⟩
    have hx : x.val • t ∈ U := by
      change x.val • t ∈ (I ^ i) • (⊤ : Submodule R T)
      exact Submodule.smul_mem_smul x.property
        (show t ∈ (⊤ : Submodule R T) by simp)
    refine ⟨⟨x.val • t, hx⟩, ?_⟩
    apply LinearMap.ext
    intro y
    change y.val • (x.val • t) = F x y t
    rw [hF, ← mul_smul, mul_comm y.val x.val]
  have hker : ∀ t : V, Submodule.inclusion hVU t ∈ LinearMap.ker g := by
    intro t
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    change y.val • t.val = 0
    have ht : t.val ∈ (I ^ (i+w)) • (⊤ : Submodule R T) := t.property
    have hzero : y.val • t.val ∈ (⊥ : Submodule R T) :=
      hkill (Submodule.smul_mem_smul y.property ht)
    simpa using hzero
  let e : V →ₗ[k] LinearMap.ker g :=
    (Submodule.inclusion hVU).codRestrict (LinearMap.ker g) hker
  have he : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker g => z.val.val) hxy
  have hdim : finrank k V ≤ finrank k (LinearMap.ker g) :=
    LinearMap.finrank_le_finrank_of_injective he
  have hrank := LinearMap.finrank_range_add_finrank_ker g
  calc
    width (side F) ≤ finrank k (LinearMap.range g) :=
      Submodule.finrank_mono hplane
    _ ≤ finrank k U - finrank k V := by omega

end RankCriteria.ProductSide

end
