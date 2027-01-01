-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.StringIndependent

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

private lemma pow_apply_pow (Y : End k T) (v : T) (a b : ℕ) :
    (Y ^ a) ((Y ^ b) v) = (Y ^ (a + b)) v := by
  rw [pow_add] <;> rfl

private lemma chain_independent (Y : End k T) (m : ℕ) (v : T)
    (hy : (Y^(m+1)) v = 0) (hv : (Y^m) v ≠ 0) :
    LinearIndependent k (fun j : Fin (m+1) => (Y ^ (j : ℕ)) v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  change (∑ i : Fin (m+1), c i • (Y ^ i.val) v) = 0 at hc
  suffices h : ∀ n : ℕ, ∀ j : Fin (m+1), j.val < n → c j = 0 by
    exact fun j => h (m+1) j j.isLt
  intro n
  induction n with
  | zero =>
    intro j hj
    omega
  | succ n ih =>
    intro j hj
    have hjm : j.val ≤ m := Nat.le_of_lt_succ j.isLt
    have hs :
        (∑ i : Fin (m+1),
          (Y ^ (m - j.val)) (c i • (Y ^ i.val) v)) = 0 := by
      rw [← map_sum, hc, map_zero]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hs
    · rw [map_smul, pow_apply_pow, Nat.sub_add_cancel hjm] at hs
      exact (smul_eq_zero.mp hs).resolve_right hv
    · intro i _ hij
      by_cases hlt : i.val < j.val
      · rw [ih i (by omega), zero_smul, map_zero]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hp : m - j.val + i.val =
            (m - j.val + i.val - (m+1)) + (m+1) := by
          omega
        rw [map_smul, pow_apply_pow, hp, ← pow_apply_pow, hy,
          map_zero, smul_zero]

theorem dimension (Y : End k T) (m : ℕ) (v : T)
    (hy : (Y^(m+1)) v = 0) (hv : (Y^m) v ≠ 0) :
    finrank k (Submodule.span k (Set.range fun j : Fin (m+1) => (Y ^ (j : ℕ)) v)) = m+1 := by
  rw [finrank_span_eq_card (chain_independent Y m v hy hv), Fintype.card_fin]

end RankCriteria.StringIndependent

end
