-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LayerDimensions

@[expose] public section
noncomputable section

namespace RankCriteria.StrictPowers

open Module

open LayerDimensions
variable {k R T : Type*} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]

theorem strict (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R]
    (T : Type*) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]
    (I : Ideal R) (r : ℕ) (hr : I^r ≠ ⊥) (hz : I^(r+1) = ⊥) :
    let d := fun i => finrank k (radical k I (⊤ : Submodule R T) i)
    d 0 = finrank k T ∧ d (r+1) = 0 ∧ ∀ i ≤ r, d (i+1) < d i := by
  let W : Submodule R T := ⊤
  have hzero : I ^ (r + 1) • W = ⊥ := by
    rw [hz]
    simp
  have hne : I ^ r • W ≠ ⊥ := by
    intro h
    apply hr
    refine eq_bot_iff.mpr ?_
    intro a ha
    apply Ideal.mem_bot.mpr
    refine FaithfulSMul.eq_of_smul_eq_smul (fun x : T => ?_)
    rw [zero_smul]
    have hx : a • x ∈ I ^ r • W :=
      Submodule.smul_mem_smul ha (show x ∈ W by simp [W])
    rw [h] at hx
    simpa using hx
  have hstrict (i : ℕ) (hi : i ≤ r) :
      I ^ (i + 1) • W < I ^ i • W := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [pow_succ', mul_smul]
      exact Submodule.smul_le.mpr fun a _ x hx =>
        (I ^ i • W).smul_mem a hx
    · intro he
      apply hne
      calc
        I ^ r • W = I ^ (r - i) • (I ^ i • W) := by
          rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hi]
        _ = I ^ (r - i) • (I ^ (i + 1) • W) := by
          rw [he]
        _ = ⊥ := by
          rw [← mul_smul, ← pow_add, ← Nat.add_assoc,
            Nat.sub_add_cancel hi, hzero]
  refine ⟨?_, ?_, ?_⟩
  · change finrank k ((I ^ 0 • W).restrictScalars k) = finrank k T
    rw [pow_zero, one_smul]
    change finrank k (⊤ : Submodule k T) = finrank k T
    simp
  · change finrank k ((I ^ (r + 1) • W).restrictScalars k) = 0
    rw [hzero]
    change finrank k (⊥ : Submodule k T) = 0
    simp
  · intro i hi
    apply Submodule.finrank_lt_finrank_of_lt
    obtain ⟨hle, hnle⟩ := lt_iff_le_not_ge.mp (hstrict i hi)
    exact lt_iff_le_not_ge.mpr ⟨hle, hnle⟩

end RankCriteria.StrictPowers

end
