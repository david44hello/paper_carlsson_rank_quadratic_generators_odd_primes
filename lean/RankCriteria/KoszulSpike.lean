-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.KoszulRows

@[expose] public section
noncomputable section

namespace RankCriteria.KoszulSpike

open Module

open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]

private lemma pow_apply_eq_zero (T : End k V) (v : V) (h : T v = 0)
    {n : ℕ} (hn : 0 < n) : (T ^ n) v = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ]
    change (T ^ n) (T v) = 0
    rw [h, map_zero]

private lemma sign_eq_one (k : Type*) [Field k] (α : ι → ℕ)
    (ha : ∀ j, Even (α j)) (i : ι) : KoszulRows.sign k α i = 1 := by
  classical
  have he : ∀ j, ∃ n : ℕ, α j = n + n := ha
  choose f hf using he
  unfold KoszulRows.sign
  simp only [hf, Finset.sum_add_distrib]
  rw [pow_add, ← mul_pow]
  simp

private lemma down_injective_pos (α β : ι → ℕ) (i : ι)
    (ha : 0 < α i) (hb : 0 < β i) (h : down β i = down α i) :
    β = α := by
  funext j
  have hj := congrFun h j
  by_cases hji : j = i
  · subst j
    simp [down] at hj
    omega
  · simpa only [down, if_neg hji] using hj

theorem hit (p : ℕ) (L : ι → End k V) (hp : 2 ≤ p)
    (α : ι → ℕ) (ha : ∀ i, Even (α i)) (i : ι) (hi : 0 < α i)
    (v : V) (hv : ∀ j, j ≠ i → L j v = 0) :
    delta p L (spike (down α i) v) = spike α ((L i ^ (p-1)) v) := by
  classical
  funext β
  change (∑ j, term p L j (spike (down α i) v) β) =
    spike α ((L i ^ (p-1)) v) β
  rw [Finset.sum_eq_single i]
  · by_cases h : β = α
    · subst β
      simp [term, hi, spike, sign_eq_one k α ha i, jump, ha i]
    · by_cases hb : 0 < β i
      · have hd : down β i ≠ down α i := by
          intro he
          exact h (down_injective_pos α β i hi hb he)
        simp [term, hb, spike, hd, h]
      · simp [term, hb, spike, h]
  · intro j _ hji
    have hj : 0 < jump p (β j) := by
      unfold jump
      split <;> omega
    have hz : (L j ^ jump p (β j)) v = 0 :=
      pow_apply_eq_zero (L j) v (hv j hji) hj
    by_cases hb : 0 < β j
    · by_cases he : down β j = down α i
      · simp [term, hb, spike, he, hz]
      · simp [term, hb, spike, he]
    · simp [term, hb]
  · simp

end RankCriteria.KoszulSpike

end
