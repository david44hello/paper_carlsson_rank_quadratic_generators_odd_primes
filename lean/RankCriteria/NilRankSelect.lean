-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.NilChoice

@[expose] public section
noncomputable section

namespace RankCriteria.NilRankSelect

open Module

variable {k A T : Type*} [Field k] [Infinite k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

def evaluate (ρ : A →ₐ[k] End k T) (v : T) : A →ₗ[k] T where
  toFun a := ρ a v
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def family (ρ : A →ₐ[k] End k T) (x : A) (j : ℕ) : T →ₗ[k] A →ₗ[k] T where
  toFun v := (evaluate ρ v).comp (LinearMap.mul k A (x^j))
  map_add' _ _ := by ext a; simp [evaluate]
  map_smul' _ _ := by ext a; simp [evaluate]

private theorem exists_max_of_bound {α : Type*} (f : α → ℕ) (a : α)
    (N : ℕ) (h : ∀ z, f z ≤ N) :
    ∃ z, ∀ u, f u ≤ f z := by
  induction N with
  | zero =>
    exact ⟨a, fun u => (h u).trans (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases he : ∃ z, f z = n.succ
    · obtain ⟨z, hz⟩ := he
      refine ⟨z, fun u => ?_⟩
      rw [hz]
      exact h u
    · apply ih
      intro u
      exact Nat.le_of_lt_succ
        (lt_of_le_of_ne (h u) (fun hu => he ⟨u, hu⟩))

/-- Maximize at the first required degree, then choose an orbit vector
simultaneously maximizing the ranks of all selected powers of that element. -/
theorem choose (ρ : A →ₐ[k] End k T) (hρ : Function.Injective ρ)
    (I : Ideal A) (hn : ∀ x ∈ I, IsNilpotent x) (b : ℕ) :
    ∃ (x : A) (v : T) (M : ℕ), x ∈ I ∧ x^M = 0 ∧
      (∀ y ∈ I, ∀ w, finrank k (LinearMap.range (family ρ y b w)) ≤
        finrank k (LinearMap.range (family ρ x b v))) ∧
      ∀ j < M, ∀ w, finrank k (LinearMap.range (family ρ x ((b+1)*j+b) w)) ≤
        finrank k (LinearMap.range (family ρ x ((b+1)*j+b) v)) := by
  let r : (↥I × T) → ℕ := fun p =>
    finrank k (LinearMap.range (family ρ p.1.val b p.2))
  have hr : ∀ p, r p ≤ finrank k T := by
    intro p
    exact Submodule.finrank_le (LinearMap.range (family ρ p.1.val b p.2))
  obtain ⟨⟨x, u⟩, hmax⟩ :=
    exists_max_of_bound r (0, 0) (finrank k T) hr
  obtain ⟨n, hnil⟩ := hn x.val x.property
  obtain ⟨v, hv⟩ :=
    NilChoice.choose (n + 1) (fun i => family ρ x.val ((b+1)*i+b))
  refine ⟨x.val, v, n + 1, x.property, ?_, ?_, ?_⟩
  · rw [pow_succ, hnil, zero_mul]
  · intro y hy w
    have hfirst (d : ℕ) (hd : d = (b+1)*0+b) :
        finrank k (LinearMap.range (family ρ x.val d u)) ≤
          finrank k (LinearMap.range (family ρ x.val d v)) := by
      subst d
      exact hv 0 (Nat.zero_le _) u
    have hzero := hfirst b (by rw [Nat.mul_zero, Nat.zero_add])
    exact (hmax (⟨y, hy⟩, w)).trans hzero
  · intro j hj w
    exact hv j (Nat.le_of_lt hj) w

end RankCriteria.NilRankSelect

end
