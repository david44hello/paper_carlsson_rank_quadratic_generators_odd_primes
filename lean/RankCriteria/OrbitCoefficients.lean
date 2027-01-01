-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MultiBox

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitCoefficients

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]
    {R C : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]

def multiplier (b : Box p s ι) : ZMod p :=
  ∏ i, if weight b i = 0 then 1 else -1

def word (J : Ideal R) (y : ι → J) (b : Box p s ι) : R :=
  ∏ i, (y i).val ^ weight b i

def lift (J : Ideal R) (y : ι → J) (u : C →ₗ[ZMod p] ZMod p) :
    C →ₗ[ZMod p] (Box p s ι → ZMod p) where
  toFun c b := multiplier b * u (word J y b • c)
  map_add' := by
    intro c d
    funext b
    simp [smul_add,mul_add]
  map_smul' := by
    intro a c
    funext b
    simp only [Pi.smul_apply, RingHom.id_apply, smul_comm _ a, map_smul,smul_eq_mul]
    ring

end RankCriteria.OrbitCoefficients

end
