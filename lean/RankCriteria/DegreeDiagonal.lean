-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.DegreeDiagonal

open Module

variable {p : ℕ} [Fact p.Prime] {C D Γ : Type*} [AddCommGroup C] [Module (ZMod p) C]
    [AddCommGroup D] [Module (ZMod p) D]

theorem degrees (e : Basis Γ (ZMod p) C) (deg : Γ → ℕ)
    (tensor : (ZMod p → C) → D)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (Δ : ℕ → C →ₗ[ZMod p] D)
    (hΔ : ∀ j x, Δ j (e x) ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → Γ, (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v}) :
    (∀ n j, p*n < j → ∀ c, Δ j c ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → Γ, p*n < ∑ l, deg (b l) ∧ tensor (e ∘ b) = v}) ∧
    ∀ (u : C →ₗ[ZMod p] ZMod p) (n : ℕ), (∀ x, deg x ≠ n → u (e x) = 0) →
      ∀ j x, deg x + j ≠ p*n → read (fun _ => u) (Δ j (e x)) = 0 := by
  constructor
  · intro n j hj c
    let T : Set D :=
      {v | ∃ b : ZMod p → Γ, p*n < ∑ l, deg (b l) ∧ tensor (e ∘ b) = v}
    have hle : Submodule.span (ZMod p) (Set.range e) ≤
        (Submodule.span (ZMod p) T).comap (Δ j) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      change Δ j (e x) ∈ Submodule.span (ZMod p) T
      have hspan : Submodule.span (ZMod p)
          {v | ∃ b : ZMod p → Γ, (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v} ≤
          Submodule.span (ZMod p) T := by
        apply Submodule.span_mono
        rintro _ ⟨b, hb, rfl⟩
        exact ⟨b, by omega, rfl⟩
      exact hspan (hΔ j x)
    have hc : c ∈ Submodule.span (ZMod p) (Set.range e) := by
      simp [e.span_eq]
    exact hle hc
  · intro u n hu j x hx
    have hzero : ∀ v ∈ Submodule.span (ZMod p)
        {v | ∃ b : ZMod p → Γ, (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v},
        read (fun _ => u) v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
          obtain ⟨b, hb, rfl⟩ := hv
          rw [hread]
          have hne : ∃ l, deg (b l) ≠ n := by
            by_contra! h
            apply hx
            rw [← hb]
            simp [h, Finset.sum_const, ZMod.card]
          obtain ⟨l, hl⟩ := hne
          apply Finset.prod_eq_zero (Finset.mem_univ l)
          exact hu (b l) hl
      | zero =>
          exact map_zero _
      | add a b _ _ ha hb =>
          rw [map_add, ha, hb, add_zero]
      | smul a b _ hb =>
          rw [map_smul, hb, smul_zero]
    exact hzero _ (hΔ j x)

end RankCriteria.DegreeDiagonal

end
