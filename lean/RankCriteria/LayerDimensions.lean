-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.LayerDimensions

open Module

variable {k R V F : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [FiniteDimensional k V] [AddCommGroup F] [Module k F]

private lemma radical_succ_le (I : Ideal R) (W : Submodule R V) (i : ℕ) :
    radical k I W (i + 1) ≤ radical k I W i := by
  intro x hx
  change x ∈ (I ^ (i + 1)) • W at hx
  change x ∈ (I ^ i) • W
  rw [pow_succ', mul_smul] at hx
  have h : I • ((I ^ i) • W) ≤ (I ^ i) • W := by
    refine Submodule.smul_le.mpr ?_
    intro a _ y hy
    exact ((I ^ i) • W).smul_mem a hy
  exact h hx

private lemma kill_pow (I : Ideal R) (W : Submodule R V) (P : ℕ)
    (hn : I ^ (P + 1) • W = ⊥) {j l : ℕ} (h : j + l = P + 1)
    {a : R} (ha : a ∈ I ^ j) {x : V} (hx : x ∈ (I ^ l) • W) :
    a • x = 0 := by
  have hm : a • x ∈ (I ^ j) • ((I ^ l) • W) :=
    Submodule.smul_mem_smul ha hx
  rw [← mul_smul, ← pow_add, h, hn] at hm
  exact hm

open Submodule LinearMap in
private lemma map_rank_sub (U : Submodule k V) (g : V →ₗ[k] F) :
    finrank k ↥(U.map g) =
      finrank k U - finrank k ↥(U ⊓ LinearMap.ker g) := by
  let h : U →ₗ[k] F := g.comp U.subtype
  have hr : LinearMap.range h = U.map g := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let e : ↥(LinearMap.ker h) ≃ₗ[k] ↥(U ⊓ LinearMap.ker g) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := LinearMap.finrank_range_add_finrank_ker h
  rw [hr, e.finrank_eq] at he
  rw [← he, Nat.add_sub_cancel]

private lemma layer_eq_sub (I : Ideal R) (W : Submodule R V)
    (f : V →ₗ[k] F) (P i : ℕ) :
    layer I W f P i =
      finrank k (radical k I W i) -
        finrank k ↥(radical k I W i ⊓ tests I f P i) := by
  unfold layer
  rw [map_rank_sub, Submodule.ker_mkQ]

private lemma width_add_rank (I : Ideal R) (W : Submodule R V) (i : ℕ) :
    widths k I W i + finrank k (radical k I W (i + 1)) =
      finrank k (radical k I W i) := by
  unfold widths
  exact Nat.sub_add_cancel
    (Submodule.finrank_mono (radical_succ_le (k := k) I W i))

/-- The effective layer is a quotient of the corresponding radical layer. -/
theorem le_width (I : Ideal R) (W : Submodule R V) (f : V →ₗ[k] F)
    (P i : ℕ) (hi : i ≤ P) (hn : I ^ (P+1) • W = ⊥) :
    layer I W f P i ≤ widths k I W i := by
  have h : radical k I W (i + 1) ≤ radical k I W i ⊓ tests I f P i := by
    refine le_inf (radical_succ_le (k := k) I W i) ?_
    intro x hx
    change ∀ a ∈ I ^ (P - i), f (a • x) = 0
    intro a ha
    have hz : a • x = 0 :=
      kill_pow I W P hn (j := P - i) (l := i + 1) (by omega) ha hx
    rw [hz, map_zero]
  rw [layer_eq_sub, widths]
  exact Nat.sub_le_sub_left (Submodule.finrank_mono h) _

/-- The terminal layer measures exactly the image if f kills
the next power and I has scalar residue field. -/
theorem last (I : Ideal R) (W : Submodule R V) (f : V →ₗ[k] F)
    (P : ℕ) (hn : I ^ (P+1) • W = ⊥)
    (hk : ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ I) :
    layer I W f P P = finrank k ↥((radical k I W P).map f) := by
  have heq : radical k I W P ⊓ tests I f P P =
      radical k I W P ⊓ LinearMap.ker f := by
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      intro x hx
      change f x = 0
      have ht : ∀ a ∈ I ^ (P - P), f (a • x) = 0 := hx.2
      have h1 : (1 : R) ∈ I ^ (P - P) := by
        rw [Nat.sub_self, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      simpa only [one_smul] using ht 1 h1
    · refine le_inf inf_le_left ?_
      intro x hx
      change ∀ a ∈ I ^ (P - P), f (a • x) = 0
      intro a _
      have hfx : f x = 0 := hx.2
      obtain ⟨c, hc⟩ := hk a
      have hz : (a - algebraMap k R c) • x = 0 := by
        apply kill_pow I W P hn (j := 1) (l := P) (by omega)
        · simpa only [pow_one] using hc
        · exact hx.1
      rw [sub_smul, sub_eq_zero] at hz
      rw [hz, IsScalarTower.algebraMap_smul, map_smul, hfx, smul_zero]
  rw [layer_eq_sub, heq, map_rank_sub]

private lemma sum_widths_add_rank (I : Ideal R) (W : Submodule R V) (P : ℕ) :
    (∑ i ∈ Finset.Icc 1 P, widths k I W i) +
      finrank k (radical k I W (P + 1)) =
        finrank k (radical k I W 1) := by
  induction P with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),
      Finset.sum_empty, zero_add]
  | succ P ih =>
    have hIcc : Finset.Icc 1 (P + 1) =
        insert (P + 1) (Finset.Icc 1 P) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : P + 1 ∉ Finset.Icc 1 P := by
      simp
    rw [hIcc, Finset.sum_insert hnot, add_comm (widths k I W (P + 1)),
      add_assoc, width_add_rank]
    exact ih

theorem sum_widths (k : Type*) [Field k] [Algebra k R] [Module k V]
    [IsScalarTower k R V] [FiniteDimensional k V]
    (I : Ideal R) (W : Submodule R V) (P : ℕ) (hn : I ^ (P+1) • W = ⊥) :
    (∑ i ∈ Finset.Icc 1 P, widths k I W i) = finrank k (radical k I W 1) ∧
    widths k I W 0 + finrank k (radical k I W 1) = finrank k (W.restrictScalars k) := by
  constructor
  · have hbot : radical k I W (P + 1) = ⊥ := by
      unfold radical
      rw [hn]
      rfl
    have hz : finrank k (radical k I W (P + 1)) = 0 := by
      rw [hbot]
      simp
    have hs := sum_widths_add_rank (k := k) I W P
    rw [hz, Nat.add_zero] at hs
    exact hs
  · have hzero : radical k I W 0 = W.restrictScalars k := by
      unfold radical
      rw [pow_zero, one_smul]
    rw [width_add_rank, hzero]

end RankCriteria.LayerDimensions

end
