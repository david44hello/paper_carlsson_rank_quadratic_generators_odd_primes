-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Separated
public import RankCriteria.Dyadic

@[expose] public section
noncomputable section

namespace RankCriteria.GrowthBudget

open Module

open Finset
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]

private theorem columns (w bin : ι → ℕ) (d N : ℕ)
    (hw : ∑ b, w b ≤ d) (hb : ∀ b, 2^(bin b) ≤ 2*w b) :
    (∑ j ∈ range N, 2^j * size bin j) ≤ 2*d := by
  calc
    _ = ∑ j ∈ range N, ∑ b, if bin b = j then 2^j else (0:ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp [size, Nat.mul_comm]
    _ = ∑ b, ∑ j ∈ range N, if bin b = j then 2^j else (0:ℕ) := Finset.sum_comm
    _ ≤ ∑ b, 2*w b := by
      apply Finset.sum_le_sum
      intro b _
      rw [Finset.sum_ite_eq]
      split
      · exact hb b
      · exact Nat.zero_le _
    _ ≤ 2*d := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hw

/-- The weighted sum from the size classes of the components and
orthogonal idempotents separated modulo a nilpotent element. -/
theorem weighted (F : ℕ → Submodule k T) (hm : Monotone F)
    (hmul : ∀ i j, ∀ u ∈ F i, ∀ v ∈ F j, u*v ∈ F (i+j))
    (x : T) (hx : IsNilpotent x) (hs : ∀ i, ∀ v ∈ F i, x*v ∈ F i)
    (d q : ℕ) (hq : 0 < q) (hT : finrank k T ≤ d*q)
    (w bin : ι → ℕ) (hw : ∑ b, w b ≤ d) (hb : ∀ b, 2^(bin b) ≤ 2*w b)
    (r : ℕ → ℕ → ℕ) (hr : ∀ i j, r i j ≤ size bin j)
    (f : ℕ → T →ₗ[k] W) (hf : ∀ i, F (2^i) ≤ LinearMap.ker (f i))
    (hdata : ∀ i j, j+3 ≤ i → 0 < r i j →
      ∃ (e : Fin (r i j) → T) (g u z : T),
        (∀ b, e b * e b = e b) ∧ (∀ b c, b ≠ c → e b * e c = 0) ∧
        (∀ t : T, ∃ v ∈ F (2*2^j), ∀ b, e b * v = e b * t) ∧
        g ∈ F (2*2^j) ∧ (∀ b, e b * g = e b * (x*z)) ∧
        (∃ v, (1 - ∑ b, e b) * (u*g - 1) = x*v) ∧
        ∀ b, 2^i+1 ≤ finrank k (LinearMap.range ((f i).comp (Algebra.lmul k T (e b)))))
    (N : ℕ) :
    (∑ i ∈ range N, (2:ℝ)^i * ∑ j ∈ range N, (r i j : ℝ)) ≤ 24*d*Real.sqrt q := by
  let D := fun a => finrank k (F a)
  let G := fun i => D (2^i) - D (2^i / 2)
  have hD : Monotone D := fun _ _ h => Submodule.finrank_mono (hm h)
  have hG : (∑ i ∈ range N, G i) ≤ d*q :=
    ScaleJump.total N d q D hD (fun a => (Submodule.finrank_le (F a)).trans hT)
  have hsep (i j : ℕ) (hij : j+3 ≤ i) :
      r i j * (2^i)^2 ≤ 8 * 2^j * G i := by
    by_cases hn : 0 < r i j
    · obtain ⟨e,g,u,z,he,ho,hproj,hgs,hg,hrest,hR⟩ := hdata i j hij hn
      have h := Separated.bound F hm hmul x hx hs i j hij e he ho hproj g u z hgs hg
        hrest (f i) (hf i) hR
      rw [Fintype.card_fin] at h
      exact h
    · simp [Nat.eq_zero_of_not_pos hn]
  apply Dyadic.weighted N d q (by positivity) (by exact_mod_cast hq) _
    (fun j => size bin j) (fun i => G i) (by intros; positivity)
    (by intros; positivity) (by intros; positivity)
  · exact_mod_cast columns w bin d N hw hb
  · exact_mod_cast hG
  · intro i j
    exact_mod_cast hr i j
  · intro i j hij
    exact_mod_cast hsep i j hij

end RankCriteria.GrowthBudget

end
