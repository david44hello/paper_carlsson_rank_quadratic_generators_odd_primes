-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SegmentCount

open Module

open Finset

/-- Pack a selected subset of the prefix into consecutive blocks, including
the final remainder. -/
theorem pack {s : ℕ} (P u b : ℕ) (hp : 0 < P)
    (B : Finset (Fin s)) (hu : ∀ i ∈ B, i.val < u)
    (hb : ∀ d : ℕ, (B.filter (fun i => i.val / P = d)).card ≤ b) :
    B.card ≤ capacity P u b := by
  let C := fun d => B.filter (fun i => i.val / P = d)
  have span (d m : ℕ) (h : ∀ i ∈ C d, i.val % P < m) : (C d).card ≤ m := by
    rw [← Finset.card_range m]
    refine Finset.card_le_card_of_injOn (fun i : Fin s => i.val % P) ?_ ?_
    · intro i hi
      exact mem_range.mpr (h i hi)
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      apply Fin.ext
      change i.val % P = j.val % P at he
      calc
        _ = i.val % P + P * (i.val / P) := (Nat.mod_add_div i.val P).symm
        _ = _ := by rw [he, hi', ← hj', Nat.mod_add_div]
  have hmap : Set.MapsTo (fun i : Fin s => i.val / P) (↑B : Set (Fin s))
      (↑(range (u/P+1)) : Set ℕ) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hu i hi).le))
  rw [Finset.card_eq_sum_card_fiberwise hmap, sum_range_succ]
  refine Nat.add_le_add ?_ (le_min (span _ _ ?_) (hb _))
  · calc
      _ ≤ ∑ _d ∈ range (u/P), min P b :=
        sum_le_sum (fun d _ => le_min (span d P (fun i _ => Nat.mod_lt _ hp)) (hb d))
      _ = _ := by simp
  · intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    have h := hu i hi'
    have ht := Nat.mod_add_div i.val P
    rw [he] at ht
    have := Nat.mod_add_div u P
    omega

end RankCriteria.SegmentCount

end
