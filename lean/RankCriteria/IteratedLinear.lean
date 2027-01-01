-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.IteratedLinear

open Module

open MvPolynomial
variable {k ι : Type*} [Field k]

private theorem deriv_prod {α : Type*} [DecidableEq α]
    (D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (L : α → MvPolynomial ι k) (c : α → k) (h : ∀ i, D (L i) = C (c i))
    (s : Finset α) :
    D (∏ i ∈ s, L i) = ∑ i ∈ s, C (c i) * ∏ j ∈ s.erase i, L j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs :
        (∑ i ∈ s, C (c i) * ∏ j ∈ (insert a s).erase i, L j) =
          L a * ∑ i ∈ s, C (c i) * ∏ j ∈ s.erase i, L j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hai : a ≠ i := by
        rintro rfl
        exact ha hi
      have he : (insert a s).erase i = insert a (s.erase i) := by
        ext j
        by_cases hj : j = a
        · subst j
          simp [hai]
        · simp [hj]
      have hnot : a ∉ s.erase i := by
        intro ha'
        exact ha (Finset.mem_erase.mp ha').2
      rw [he, Finset.prod_insert hnot]
      ring
    rw [Finset.prod_insert ha, D.leibniz, h a, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, hs, smul_eq_mul, smul_eq_mul]
    ring

theorem leading {α : Type*} (D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (L : α → MvPolynomial ι k) (c : α → k) (h : ∀ i, D (L i) = C (c i))
    (s : Finset α) :
    (D.toLinearMap ^ s.card) (∏ i ∈ s, L i) = C ((s.card.factorial : k) * ∏ i ∈ s, c i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s = ∅
    · subst s
      simp
    have hpos : 0 < s.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    let n := s.card - 1
    have hcard : s.card = n + 1 := (Nat.sub_add_cancel hpos).symm
    have hpow :
        D.toLinearMap ^ s.card = D.toLinearMap ^ n * D.toLinearMap := by
      rw [hcard, pow_succ]
    rw [hpow, Module.End.mul_apply]
    change (D.toLinearMap ^ n) (D (∏ i ∈ s, L i)) = _
    rw [deriv_prod D L c h s, map_sum]
    have hterm : ∀ i ∈ s,
        (D.toLinearMap ^ n) (C (c i) * ∏ j ∈ s.erase i, L j) =
          C ((n.factorial : k) * ∏ j ∈ s, c j) := by
      intro i hi
      have hsize : (s.erase i).card = n := Finset.card_erase_of_mem hi
      have hrec := ih (s.erase i) (Finset.erase_ssubset hi)
      rw [hsize] at hrec
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, hrec,
        MvPolynomial.smul_eq_C_mul, ← map_mul, mul_left_comm (c i),
        Finset.mul_prod_erase s c hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      hcard, Nat.factorial_succ]
    simp only [Nat.cast_mul, map_mul, map_natCast, mul_assoc]

end RankCriteria.IteratedLinear

end
