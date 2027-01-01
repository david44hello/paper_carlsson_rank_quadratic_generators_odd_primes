-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.FourRank
public import RankCriteria.PlaneImage
public import RankCriteria.ProductSide
public import RankCriteria.LayerSum

@[expose] public section
noncomputable section

namespace RankCriteria.LayerPairing

open Module

open LayerDimensions Planes
variable {k R T : Type*} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T] [Infinite k]

def action (k : Type*) [Field k] [Algebra k R]
    (T : Type*) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    (I : Ideal R) (i j : ℕ) (z : R) :
    ↥(I^i) →ₗ[k] ↥(I^j) →ₗ[k] End k T where
  toFun a :=
    { toFun := fun b => Algebra.lsmul k R T (z * (a.val * b.val))
      map_add' := by
        intro b b'
        simp [mul_add]
      map_smul' := by
        intro c b
        simp [mul_smul_comm] }
  map_add' := by
    intro a a'
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro t
    change (z * ((a.val+a'.val) * b.val)) • t =
      (z*(a.val*b.val)) • t + (z*(a'.val*b.val)) • t
    rw [add_mul,mul_add,add_smul]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro t
    change (z * ((c • a.val) * b.val)) • t = c • (z*(a.val*b.val)) • t
    rw [smul_mul_assoc,mul_smul_comm,smul_assoc]

theorem paired (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R] [Infinite k]
    (T : Type*) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]
    (I : Ideal R) (i j w : ℕ) (hz : I^(i+j+w) = ⊥) :
    let d := fun i => finrank k (radical k I (⊤ : Submodule R T) i)
    finrank k ↥(I^(i+j)) ≤ LayerSum.width d i w * LayerSum.width d j w := by
  let F := action k T I i j 1
  have hF (a b t) : F a b t = (a.val * b.val) • t := by
    change (1 * (a.val * b.val)) • t = _
    rw [one_mul]
  have hG (a b t) : F.flip a b t = (a.val * b.val) • t := by
    rw [mul_comm]
    exact hF b a t
  rw [← PlaneImage.width_of_image k I i j F hF]
  exact (FourRank.inequality F).trans (Nat.mul_le_mul
    (ProductSide.upper I i j w hz F hF)
    (ProductSide.upper I j i w (by rwa [Nat.add_comm j i]) F.flip hG))

end RankCriteria.LayerPairing

end
