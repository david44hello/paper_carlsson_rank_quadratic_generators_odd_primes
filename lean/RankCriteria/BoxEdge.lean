-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MultiBox

@[expose] public section
noncomputable section

namespace RankCriteria.BoxEdge

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]

private lemma weight_ceiling (p s : ℕ) [Fact p.Prime] (hs : s = p-1) (i j : ι) :
    weight (ceiling p s i) j = if j = i then p-1 else 0 := by
  have h : p - 1 ≤ s := by omega
  unfold ceiling
  rw [dif_pos h]
  by_cases hj : j = i <;> simp [weight, hj]

private lemma step_apply (i : ι) (b c : Box p s ι) :
    ((step p s i).mulVec (Pi.single b 1)) c =
      if c = lower i b then coeff p (weight b i) else 0 := by
  change (∑ d : Box p s ι, step p s i c d *
    (Pi.single b (1 : ZMod p) : Box p s ι → ZMod p) d) = _
  rw [Finset.sum_eq_single b]
  · simp [step]
  · intro d _ hd
    rw [Pi.single_eq_of_ne hd, mul_zero]
  · simp

private lemma edge_aux (i : ι) (n : ℕ) (b : Box p s ι)
    (hi : weight b i = n + 1)
    (hoff : ∀ j : ι, j ≠ i → weight b j = 0) :
    (step p s i ^ (n + 1)).mulVec (Pi.single b 1) =
      -Pi.single (zero p s ι) 1 := by
  induction n generalizing b with
  | zero =>
    have hl : lower i b = zero p s ι := by
      apply Subtype.ext
      funext j
      apply Fin.ext
      change weight b j - (if j = i then 1 else 0) = 0
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj, hoff j hj]
    simp only [Nat.zero_add, pow_one]
    funext c
    rw [step_apply, hl, hi]
    by_cases hc : c = zero p s ι
    · subst c
      simp [coeff]
    · simp [hc, Pi.single_eq_of_ne hc]
  | succ n ih =>
    have hcoeff : coeff p (n.succ + 1) = 1 := by
      unfold coeff
      rw [if_neg (by omega), if_neg (by omega)]
    have hstep : (step p s i).mulVec (Pi.single b 1) =
        Pi.single (lower i b) 1 := by
      funext c
      rw [step_apply, hi, hcoeff]
      by_cases hc : c = lower i b
      · subst c
        simp
      · simp [hc, Pi.single_eq_of_ne hc]
    rw [pow_succ, ← Matrix.mulVec_mulVec, hstep]
    apply ih
    · change weight b i - (if i = i then 1 else 0) = n + 1
      rw [if_pos rfl, hi]
      omega
    · intro j hj
      change weight b j - (if j = i then 1 else 0) = 0
      rw [hoff j hj, if_neg hj]

theorem edge (p s : ℕ) [Fact p.Prime] (hs : s = p-1) (i : ι) :
    (step p s i^(p-1)).mulVec (Pi.single (ceiling p s i) 1) =
      -Pi.single (zero p s ι) 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have hpow : p - 1 = p - 2 + 1 := by omega
  rw [hpow]
  apply edge_aux
  · rw [weight_ceiling p s hs i i, if_pos rfl, hpow]
  · intro j hj
    rw [weight_ceiling p s hs i j, if_neg hj]

theorem other (p s : ℕ) [Fact p.Prime] (hs : s = p-1) (i j : ι) (h : j ≠ i) :
    (step p s j).mulVec (Pi.single (ceiling p s i) 1) = 0 := by
  funext c
  rw [step_apply, weight_ceiling p s hs i j, if_neg h]
  simp [coeff]

end RankCriteria.BoxEdge

end
