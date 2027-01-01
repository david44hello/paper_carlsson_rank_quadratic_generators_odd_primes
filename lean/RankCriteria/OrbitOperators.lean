-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.OrbitCoefficients

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitOperators

open Module

open MultiBox OrbitCoefficients
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p s : ℕ} [Fact p.Prime]
    {R C : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]

private theorem one_add_nilpotent_pow (x : R) (hx : x ^ p = 0) :
    (1 + x) ^ p = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · letI : Nontrivial R := hR
    letI : CharP R p := by
      refine ⟨fun n => ?_⟩
      have h :
          (algebraMap (ZMod p) R (n : ZMod p) =
            algebraMap (ZMod p) R 0) ↔ (n : ZMod p) = 0 :=
        (algebraMap (ZMod p) R).injective.eq_iff
      rw [map_natCast, map_zero] at h
      exact h.trans (CharP.cast_eq_zero_iff (ZMod p) p n)
    change frobenius R p (1 + x) = 1
    rw [map_add, map_one]
    change (1 : R) + x ^ p = 1
    rw [hx, add_zero]

theorem operators (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (v : C →ₗ[ZMod p] (Box p s ι → ZMod p)) :
    let t := fun i => forward p s i
    let f := fun i => back (p := p) C J y i
    ((∀ c i, v ((y i).val • c) = (step p s i).mulVec (v c)) →
      ∀ i c, v (f i c) = (t i ^ (p-1)).mulVec (v c)) ∧
    ((∀ i c, (t i).mulVec (v (f i c)) = v c) →
      ∀ c i, v ((y i).val • c) = (step p s i).mulVec (v c)) := by
  intro t f
  constructor
  · intro h i c
    have hstep (d : C) :
        v ((1 + (y i).val) • d) = (t i).mulVec (v d) := by
      rw [add_smul, one_smul, map_add, h d i]
      dsimp only [t, forward]
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
    have hpow (n : ℕ) :
        v (((1 + (y i).val) ^ n) • c) = (t i ^ n).mulVec (v c) := by
      induction n with
      | zero =>
        simp only [pow_zero, one_smul, Matrix.one_mulVec]
      | succ n ih =>
        rw [pow_succ', mul_smul, hstep, ih, Matrix.mulVec_mulVec, pow_succ']
    exact hpow (p - 1)
  · intro h c i
    have hback : f i ((1 + (y i).val) • c) = c := by
      change ((1 + (y i).val) ^ (p - 1)) • ((1 + (y i).val) • c) = c
      rw [← mul_smul, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos,
        one_add_nilpotent_pow (y i).val (hn i), one_smul]
    have he := h i ((1 + (y i).val) • c)
    rw [hback] at he
    change (1 + step p s i).mulVec (v c) = v ((1 + (y i).val) • c) at he
    rw [Matrix.add_mulVec, Matrix.one_mulVec, add_smul, one_smul, map_add] at he
    exact add_left_cancel he.symm

end RankCriteria.OrbitOperators

end
