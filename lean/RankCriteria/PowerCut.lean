-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.PowerCut

open Module

variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]

/-- A length-D product vanishing modulo x lifts to vanishing on the
module after q consecutive groups. -/
theorem repeated (x : R) (B : L →ₗ[k] R) (H : Submodule k L)
    (D q : ℕ) (hx : ∀ v : V, x^q • v = 0)
    (hc : ∀ l : List L, l.length = D → (∀ y ∈ l, y ∈ H) →
      ∀ v : V, ∃ u : V, (l.map B).prod • v = x • u) :
    ∀ l : List L, l.length = D*q → (∀ y ∈ l, y ∈ H) → ∀ v : V,
      (l.map B).prod • v = 0 := by
  have hpow : ∀ n : ℕ, ∀ l : List L, l.length = D*n →
      (∀ y ∈ l, y ∈ H) → ∀ v : V,
        ∃ u : V, (l.map B).prod • v = x^n • u := by
    intro n
    induction n with
    | zero =>
      intro l _ _ v
      exact ⟨(l.map B).prod • v, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro l hlen hmem v
      rw [Nat.mul_succ] at hlen
      have ht : (l.take D).length = D := by
        rw [List.length_take]
        omega
      have hd : (l.drop D).length = D*n := by
        rw [List.length_drop]
        omega
      have hparts : ∀ y ∈ (l.take D ++ l.drop D), y ∈ H := by
        rw [List.take_append_drop]
        exact hmem
      obtain ⟨u, hu⟩ := ih (l.drop D) hd
        (fun y hy => hparts y (List.mem_append.mpr (Or.inr hy))) v
      obtain ⟨w, hw⟩ := hc (l.take D) ht
        (fun y hy => hparts y (List.mem_append.mpr (Or.inl hy))) u
      refine ⟨w, ?_⟩
      calc
        (l.map B).prod • v =
            ((l.take D).map B).prod • (((l.drop D).map B).prod • v) := by
              rw [← mul_smul, ← List.prod_append, ← List.map_append,
                List.take_append_drop]
        _ = x^n • (((l.take D).map B).prod • u) := by
              rw [hu, smul_comm ((l.take D).map B).prod (x^n) u]
        _ = x^(n+1) • w := by
              rw [hw, pow_succ, mul_smul]
  intro l hlen hmem v
  obtain ⟨u, hu⟩ := hpow q l hlen hmem v
  exact hu.trans (hx u)

end RankCriteria.PowerCut

end
