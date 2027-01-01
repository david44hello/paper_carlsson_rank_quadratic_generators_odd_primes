-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.KoszulSigns

@[expose] public section
noncomputable section

namespace RankCriteria.RowHomotopy

open Module

open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]

def up (α : ι → ℕ) (i : ι) (j : ι) := if j = i then α j + 1 else α j

def retract (i : ι) (H : ℕ → End k V) (F : (ι → ℕ) → V) (α : ι → ℕ) :=
  KoszulRows.sign k α i • H (α i) (F (up α i))

private lemma down_up (α : ι → ℕ) (i : ι) :
    down (up α i) i = α := by
  funext j
  by_cases hj : j = i <;> simp [down, up, hj]

private lemma up_down (α : ι → ℕ) (i : ι) (ha : 0 < α i) :
    up (down α i) i = α := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [up, down, Nat.sub_add_cancel (Nat.succ_le_of_lt ha)]
  · simp [up, down, hj]

private lemma up_down_comm (α : ι → ℕ) (i j : ι) (hji : j ≠ i) :
    up (down α j) i = down (up α i) j := by
  funext t
  by_cases ht : t = i
  · subst t
    simp [up, down, Ne.symm hji]
  · simp only [up, down, if_neg ht]

private lemma sign_up_self (α : ι → ℕ) (i : ι) :
    sign k (up α i) i = sign k α i := by
  unfold sign
  refine congrArg (fun n : ℕ => (-1 : k) ^ n) ?_
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hji : j < i := (Finset.mem_filter.mp hj).2
  simp only [up, if_neg (ne_of_lt hji)]

private lemma sign_down_self (α : ι → ℕ) (i : ι) (ha : 0 < α i) :
    sign k (down α i) i = sign k α i := by
  have hs := sign_up_self (k := k) (down α i) i
  rw [up_down α i ha] at hs
  exact hs.symm

private lemma sign_mul_self (α : ι → ℕ) (i : ι) :
    sign k α i * sign k α i = (1 : k) := by
  unfold sign
  rw [← mul_pow]
  simp

private lemma cross_sign (α : ι → ℕ) (i j : ι) (hji : j ≠ i)
    (ha : 0 < α i) (hj : 0 < α j) :
    sign k α j * sign k (down α j) i =
      -(sign k α i * sign k (up α i) j) := by
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · have hp : 0 < up α i j := by
      simpa only [up, if_neg hji] using hj
    have hs := (KoszulSigns.shift (k := k) (up α i) j i hp hlt).2
    rw [down_up] at hs
    rw [(KoszulSigns.shift (k := k) α j i hj hlt).1, ← hs,
      mul_neg, mul_comm (sign k α j)]
  · have hp : 0 < up α i i := by simp [up]
    have hs := (KoszulSigns.shift (k := k) (up α i) i j hp hlt).1
    rw [down_up] at hs
    rw [(KoszulSigns.shift (k := k) α i j ha hlt).2, hs,
      neg_mul, mul_comm (sign k (up α i) j)]

set_option maxHeartbeats 400000 in
private lemma diagonal (p : ℕ) (L : ι → End k V) (i : ι) (H : ℕ → End k V)
    (h : ∀ n : ℕ, 0 < n → L i ^ jump p n * H (n-1) + H n * L i ^ jump p (n+1) = 1)
    (F : (ι → ℕ) → V) (α : ι → ℕ) (ha : 0 < α i) :
    term p L i (retract i H F) α +
      sign k α i • H (α i) (term p L i F (up α i)) = F α := by
  have hu : 0 < up α i i := by simp [up]
  have hui : up α i i = α i + 1 := by simp [up]
  have hdi : down α i i = α i - 1 := by simp [down]
  have hv := congrArg (fun T : End k V => T (F α)) (h (α i) ha)
  simp only [term, if_pos ha, if_pos hu]
  simp only [retract, hdi, hui, up_down α i ha, down_up,
    sign_down_self α i ha, sign_up_self, map_smul, smul_smul,
    sign_mul_self, one_smul]
  exact hv

set_option maxHeartbeats 400000 in
private lemma off_diagonal (p : ℕ) (L : ι → End k V) (i : ι) (H : ℕ → End k V)
    (hc : ∀ j, j ≠ i → ∀ n, Commute (H n) (L j))
    (F : (ι → ℕ) → V) (α : ι → ℕ) (ha : 0 < α i)
    (j : ι) (hji : j ≠ i) :
    term p L j (retract i H F) α +
      sign k α i • H (α i) (term p L j F (up α i)) = 0 := by
  have huj : up α i j = α j := by simp [up, hji]
  by_cases hj : 0 < α j
  · have hdi : down α j i = α i := by simp [down, Ne.symm hji]
    have hcomm : H (α i) * L j ^ jump p (α j) =
        L j ^ jump p (α j) * H (α i) :=
      (hc j hji (α i)).pow_right (jump p (α j))
    have happ (v : V) :
        H (α i) ((L j ^ jump p (α j)) v) =
          (L j ^ jump p (α j)) (H (α i) v) := by
      have he := congrArg (fun T : End k V => T v) hcomm
      exact he
    simp only [term, huj, if_pos hj, retract, hdi,
      up_down_comm α i j hji, map_smul, smul_smul]
    rw [happ, cross_sign α i j hji ha hj, neg_smul, neg_add_cancel]
  · simp only [term, huj, if_neg hj, map_zero, smul_zero, add_zero]

theorem cancel (p : ℕ) (L : ι → End k V) (i : ι) (H : ℕ → End k V)
    (h : ∀ n : ℕ, 0 < n → L i ^ jump p n * H (n-1) + H n * L i ^ jump p (n+1) = 1)
    (hc : ∀ j, j ≠ i → ∀ n, Commute (H n) (L j))
    (F : (ι → ℕ) → V) (α : ι → ℕ) (ha : 0 < α i) :
    delta p L (retract i H F) α + retract i H (delta p L F) α = F α := by
  change (∑ j, term p L j (retract i H F) α) +
    sign k α i • H (α i) (∑ j, term p L j F (up α i)) = F α
  rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · exact diagonal p L i H h F α ha
  · intro j _ hji
    exact off_diagonal p L i H hc F α ha j hji
  · simp

end RankCriteria.RowHomotopy

end
