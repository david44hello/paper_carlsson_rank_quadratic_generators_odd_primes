-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.OperatorDivisibility
public import RankCriteria.TripleSpace

@[expose] public section
noncomputable section

namespace RankCriteria.TripleConclusion

open Module

variable {k L Q C : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    [AddCommGroup C] [Module k C]
    (p : ℕ) [Fact p.Prime] [CharP k p]

/-- A family with all triple relations and an invertible member
forces divisibility even if no specific member is fixed in advance. -/
theorem divides (Z : L →ₗ[k] Q →ₗ[k] C)
    (htr : ∀ f : Dual k L, ∃ P : C →ₗ[k] Q, ∀ v w,
      (Z w).comp (P.comp (Z v)) - (Z v).comp (P.comp (Z w)) =
        f v • Z w - f w • Z v)
    (hinv : ∃ v, Function.Bijective (Z v)) :
    p ^ (finrank k L - 1) ∣ finrank k Q := by
  obtain ⟨v,hv⟩ := hinv
  by_cases h : v = 0
  · subst v
    have : Subsingleton Q := ⟨fun x y => hv.1 (by simp)⟩
    rw [show finrank k Q = 0 from Module.finrank_zero_of_subsingleton]
    exact dvd_zero _
  by_cases hzero : finrank k L = 0
  · simp [hzero]
  let e := LinearEquiv.ofBijective (Z v) hv
  obtain ⟨Z', P', hi, hr⟩ := TripleSpace.adapt Z htr v h e rfl (finrank k L - 1) (by omega)
  exact OperatorDivisibility.triple_divisibility p Z' P' hi hr

end RankCriteria.TripleConclusion

end
