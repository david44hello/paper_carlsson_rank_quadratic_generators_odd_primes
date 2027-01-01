-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Contraction

open Module

variable {k D V W : Type*} [Field k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

omit [FiniteDimensional k D] in
private lemma proportional_of_eval
    (F : V →ₗ[k] Dual k D) (a : D)
    (h : ∀ u, F u a = 0 → F u = 0)
    (x : V) (hx : F x ≠ 0) (y : V) :
    ∃ c : k, F y = c • F x := by
  have hxa : F x a ≠ 0 := fun ha => hx (h x ha)
  let c : k := F y a / F x a
  have hc : c * F x a = F y a := div_mul_cancel₀ _ hxa
  have hneg : (-c) • F x = -(c • F x) := by ext b; simp
  have hz : F (y + (-c) • x) a = 0 := by
    rw [map_add, map_smul, hneg, ← sub_eq_add_neg, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hc, sub_self]
  have he := h (y + (-c) • x) hz
  rw [map_add, map_smul, hneg, ← sub_eq_add_neg] at he
  exact ⟨c, sub_eq_zero.mp he⟩

/-- A bilinear family spanning at least two directions has a nonzero
member vanishing at each chosen point. -/
theorem exists_contraction (B : V →ₗ[k] W →ₗ[k] Dual k D)
    (hr : 2 ≤ finrank k ↥(Submodule.span k (Set.range (fun t : V × W => B t.1 t.2))))
    (a : D) : ∃ v w, B v w ≠ 0 ∧ B v w a = 0 := by
  have hline : ∀ p : Dual k D, ¬ (∀ v w, ∃ c : k, B v w = c • p) := by
    intro p hp
    let L : k →ₗ[k] Dual k D := (LinearMap.id : k →ₗ[k] k).smulRight p
    have hle : Submodule.span k (Set.range (fun t : V × W => B t.1 t.2)) ≤
        LinearMap.range L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨v, w⟩, rfl⟩
      obtain ⟨c, hc⟩ := hp v w
      exact ⟨c, hc.symm⟩
    have hdim : 2 ≤ finrank k k :=
      le_trans hr (le_trans (Submodule.finrank_mono hle)
        (LinearMap.finrank_range_le L))
    rw [Module.finrank_self] at hdim
    omega
  have hex : ∃ x y, B x y ≠ 0 := by
    by_contra hn
    apply hline 0
    intro v w
    have hz : B v w = 0 := by
      by_contra hv
      exact hn ⟨v, w, hv⟩
    exact ⟨0, by rw [hz, zero_smul]⟩
  obtain ⟨x, y, hxy⟩ := hex
  by_contra hf
  have h : ∀ v w, B v w a = 0 → B v w = 0 := by
    intro v w ha
    by_contra hv
    exact hf ⟨v, w, hv, ha⟩
  have row : ∀ v w, B v w ≠ 0 → ∀ z, ∃ c : k, B v z = c • B v w := by
    intro v w hw z
    exact proportional_of_eval (B v) a (h v) w hw z
  have col : ∀ v w, B v w ≠ 0 → ∀ z, ∃ c : k, B z w = c • B v w := by
    intro v w hv z
    exact proportional_of_eval (B.flip w) a (fun u => h u w) v hv z
  apply hline (B x y)
  intro v w
  by_cases hxw : B x w = 0
  · by_cases hvy : B v y = 0
    · have h₁ : B (x + v) y = B x y := by
        rw [map_add, LinearMap.add_apply, hvy, add_zero]
      have h₂ : B (x + v) w = B v w := by
        rw [map_add, LinearMap.add_apply, hxw, zero_add]
      have hne : B (x + v) y ≠ 0 := by
        rw [h₁]
        exact hxy
      have hmul := row (x + v) y hne w
      rw [h₁, h₂] at hmul
      exact hmul
    · obtain ⟨c, hc⟩ := col x y hxy v
      obtain ⟨d, hd⟩ := row v y hvy w
      exact ⟨d * c, by rw [hd, hc, mul_smul]⟩
  · obtain ⟨c, hc⟩ := row x y hxy w
    obtain ⟨d, hd⟩ := col x w hxw v
    exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

end RankCriteria.Contraction

end
