-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.OrbitCoefficients

@[expose] public section
noncomputable section

namespace RankCriteria.ZeroReading

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]
    {R C : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open OrbitCoefficients

theorem extraction (J : Ideal R) (y : ι → J) (u : C →ₗ[ZMod p] ZMod p)
    (s : ℕ) (c : C) :
    (∑ b : Box p s ι, lift J y u c b * basisFun b 0) = u c := by
  rw [Finset.sum_eq_single (MultiBox.zero p s ι)]
  · simp [lift, multiplier, word, basisFun, digit, weight, MultiBox.zero]
  · intro b _ hb
    have hex : ∃ i, weight b i ≠ 0 := by
      by_contra! h
      apply hb
      apply Subtype.ext
      funext i
      apply Fin.ext
      simpa [weight, MultiBox.zero] using h i
    obtain ⟨i, hi⟩ := hex
    have hzero : basisFun b 0 = 0 := by
      unfold basisFun
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hpos : 0 < weight b i := Nat.pos_of_ne_zero hi
      simp [digit, hi, Nat.choose_eq_zero_of_lt hpos]
    rw [hzero, mul_zero]
  · simp

end RankCriteria.ZeroReading

end
