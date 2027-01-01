-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordLevel
public import RankCriteria.CoordinateChoice

@[expose] public section
noncomputable section

namespace RankCriteria.BinarySeparator

open Module

open WordLevel
variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]
variable {ι : Type*} [Fintype ι] [FiniteDimensional k L]

theorem binary (B : L →ₗ[k] T) (x : T)
    (φ : ι → T →ₐ[k] k) (ψ : T →ₐ[k] k)
    (hl : LinearIndependent k (fun i => (φ i).toLinearMap.comp B))
    (v : L) (h : ∀ i, φ i (B v) = 1) (hv : ψ (B v) = 1)
    (hne : ∀ i, (φ i).toLinearMap.comp B ≠ ψ.toLinearMap.comp B) :
    ∃ y ∈ level x B 2, (∀ i, φ i y = 0) ∧ ψ y ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ := CoordinateChoice.separate
    (fun i => (φ i).toLinearMap.comp B) hl
  change ∀ i j, φ i (B (u j)) = if i = j then (1 : k) else 0 at hu
  obtain ⟨hmono, _, hB, _, hmul⟩ := WordLevel.filtered x B
  have hsum (ρ : T →ₐ[k] k) (hρ : ρ (B v) = 1) :
      ρ (B (v - ∑ j, u j)) = 1 - ∑ j, ρ (B (u j)) := by
    simp only [map_sub, map_sum, hρ]
  by_cases hw : ψ (B (v - ∑ j, u j)) = 0
  · have hex : ∃ i, ψ (B (u i)) ≠ 0 := by
      by_contra! hall
      rw [hsum ψ hv] at hw
      simp [hall] at hw
    obtain ⟨i, hi⟩ := hex
    have hexz : ∃ z : L, ψ (B z) ≠ φ i (B z) := by
      by_contra! heq
      apply hne i
      apply LinearMap.ext
      intro z
      exact (heq z).symm
    obtain ⟨z, hz⟩ := hexz
    have heval (ρ : T →ₐ[k] k) (hρ : ρ (B v) = 1) :
        ρ (B (z - φ i (B z) • v)) = ρ (B z) - φ i (B z) := by
      change (ρ.toLinearMap.comp B) (z - φ i (B z) • v) = _
      rw [map_sub, map_smul, smul_eq_mul]
      change ρ (B z) - φ i (B z) * ρ (B v) = _
      rw [hρ, mul_one]
    refine ⟨B (u i) * B (z - φ i (B z) • v),
      hmul 1 1 _ (hB _) _ (hB _), ?_, ?_⟩
    · intro j
      rw [map_mul, hu j i]
      by_cases hji : j = i
      · subst j
        rw [heval (φ i) (h i), sub_self, mul_zero]
      · rw [if_neg hji, zero_mul]
    · rw [map_mul, heval ψ hv]
      exact mul_ne_zero hi (sub_ne_zero.mpr hz)
  · refine ⟨B (v - ∑ j, u j),
      hmono (show 1 ≤ 2 by decide) (hB _), ?_, hw⟩
    intro i
    rw [hsum (φ i) (h i)]
    simp [hu]

end RankCriteria.BinarySeparator

end
