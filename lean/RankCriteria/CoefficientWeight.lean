-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.OrbitStep
public import RankCriteria.ZeroReading
public import RankCriteria.WordIdeal
public import RankCriteria.WeightDecrease

@[expose] public section
noncomputable section

namespace RankCriteria.CoefficientWeight

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]
    {R C : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open OrbitCoefficients

private theorem many (J : Ideal R) (y : ι → J)
    (v : C →ₗ[ZMod p] (Box p s ι → ZMod p))
    (hv : ∀ c i, v ((y i).val • c) = (step p s i).mulVec (v c))
    (l : List ι) (c : C) :
    v ((l.map fun i => (y i).val).prod • c) = (l.map (step p s)).prod.mulVec (v c) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_smul,hv,ih,Matrix.mulVec_mulVec]

/-- Passage between a filtered cocycle and equivariant polynomial
coefficients. Evaluation is the constant coefficient in this basis. -/
theorem criterion (J : Ideal R) (y : ι → J)
    (hy : Ideal.span (Set.range fun i => (y i).val) = J) (hn : ∀ i, (y i).val^p = 0)
    (u : C →ₗ[ZMod p] ZMod p) (s : ℕ) (bd : End R C) (hc : ∀ c, u (bd c) = 0) :
    (∀ r ∈ J^(s+1), ∀ c, u (r • c) = 0) ↔
    ∃ v : C →ₗ[ZMod p] (Box p s ι → ZMod p),
      (∀ c, v (bd c) = 0) ∧
      (∀ c i, v ((y i).val • c) = (step p s i).mulVec (v c)) ∧
      ∀ c, (∑ b, v c b * basisFun b 0) = u c := by
  constructor
  · intro h
    refine ⟨lift J y u,?_,OrbitStep.equation J y hn u h,ZeroReading.extraction J y u s⟩
    intro c
    funext b
    change multiplier b * u (word J y b • bd c) = 0
    rw [← map_smul,hc,mul_zero]
  · rintro ⟨v,_,hv,he⟩ r hr c
    have hsub : ∀ z ∈ J^(s+1) • (⊤ : Submodule R C), z ∈ LinearMap.ker u := by
      refine WordIdeal.spanning J y hy _ _ ?_
      intro l hl w
      rw [LinearMap.mem_ker,← he,many J y v hv,WeightDecrease.vanishes p s l (by omega)]
      simp
    exact hsub _ (Submodule.smul_mem_smul hr (Submodule.mem_top : c ∈ (⊤ : Submodule R C)))

end RankCriteria.CoefficientWeight

end
