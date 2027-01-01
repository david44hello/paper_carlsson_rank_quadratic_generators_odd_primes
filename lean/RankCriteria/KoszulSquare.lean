-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.KoszulSigns

@[expose] public section
noncomputable section

namespace RankCriteria.KoszulSquare

open Module

open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]

private theorem jump_pair (p a : ℕ) (hp : 2 ≤ p) (ha : 0 < a) :
    jump p a + jump p (a - 1) = p := by
  simp only [jump, Nat.even_iff]
  split_ifs <;> omega

private theorem delta_twice_apply (p : ℕ) (L : ι → End k V)
    (F : (ι → ℕ) → V) (α : ι → ℕ) :
    delta p L (delta p L F) α =
      ∑ i, ∑ j, term p L i (term p L j F) α := by
  change (∑ i, term p L i (delta p L F) α) = _
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : 0 < α i
  · have hd : delta p L F (down α i) =
        ∑ j, term p L j F (down α i) := rfl
    simp only [term, if_pos hi, hd, map_sum, Finset.smul_sum]
  · simp [term, hi]

private theorem diagonal_term (p : ℕ) (L : ι → End k V) (hp : 2 ≤ p)
    (hn : ∀ i, (L i)^p = 0) (F : (ι → ℕ) → V) (α : ι → ℕ) (i : ι) :
    term p L i (term p L i F) α = 0 := by
  by_cases hi : 0 < α i
  · by_cases hi' : 0 < down α i i
    · have hd : down α i i = α i - 1 := by simp [down]
      have hpow :
          (L i)^jump p (α i) * (L i)^jump p (down α i i) = 0 := by
        rw [← pow_add, hd, jump_pair p (α i) hp hi, hn i]
      have hact (v : V) :
          ((L i)^jump p (α i)) (((L i)^jump p (down α i i)) v) = 0 :=
        congrArg (fun f : End k V => f v) hpow
      simp only [term, if_pos hi, if_pos hi', map_smul, hact, smul_zero]
    · simp [term, hi, hi']
  · simp [term, hi]

private theorem down_comm_of_lt (α : ι → ℕ) (i j : ι) (hij : i < j) :
    down (down α i) j = down (down α j) i := by
  funext t
  by_cases ht : t = i
  · subst t
    simp [down, hij.ne]
  · simp [down, ht]

private theorem mixed_term (p : ℕ) (L : ι → End k V)
    (hc : ∀ i j, Commute (L i) (L j))
    (F : (ι → ℕ) → V) (α : ι → ℕ) (i j : ι) (hij : i < j) :
    term p L i (term p L j F) α =
      -term p L j (term p L i F) α := by
  have hji : down α i j = α j := by simp [down, hij.ne']
  have hij' : down α j i = α i := by simp [down, hij.ne]
  by_cases hi : 0 < α i
  · by_cases hj : 0 < α j
    · obtain ⟨hsj, hsi⟩ := KoszulSigns.shift (k := k) α i j hi hij
      have hd := down_comm_of_lt α i j hij
      have hpow :
          (L i)^jump p (α i) * (L j)^jump p (α j) =
            (L j)^jump p (α j) * (L i)^jump p (α i) :=
        (((hc i j).pow_left (jump p (α i))).pow_right (jump p (α j))).eq
      have hact (v : V) :
          ((L i)^jump p (α i)) (((L j)^jump p (α j)) v) =
            ((L j)^jump p (α j)) (((L i)^jump p (α i)) v) :=
        congrArg (fun f : End k V => f v) hpow
      simp only [term, hji, hij', if_pos hi, if_pos hj, hsj, hsi, hd,
        map_smul, hact]
      rw [neg_smul, smul_neg, smul_comm (sign k α i) (sign k α j)]
    · simp [term, hi, hj, hji, hij']
  · simp [term, hi, hij']

private theorem cancel_double_sum (f : ι → ι → V)
    (hd : ∀ i, f i i = 0)
    (hs : ∀ i j, i < j → f i j = -f j i) :
    (∑ i, ∑ j, f i j) = 0 := by
  let g : ι → ι → V := fun i j => if i < j then f i j else 0
  have h (i j : ι) : f i j = g i j - g j i := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [g, hij, not_lt_of_ge hij.le]
    · subst j
      simp [g, hd]
    · simp [g, hij, not_lt_of_ge hij.le, hs j i hij]
  calc
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, (g i j - g j i) := by
      exact Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => h i j))
    _ = (∑ i, ∑ j, g i j) - (∑ i, ∑ j, g j i) := by
      simp only [Finset.sum_sub_distrib]
    _ = 0 := by
      rw [Finset.sum_comm, sub_self]

theorem square (p : ℕ) (L : ι → End k V) (hp : 2 ≤ p)
    (hc : ∀ i j, Commute (L i) (L j)) (hn : ∀ i, (L i)^p = 0)
    (F : (ι → ℕ) → V) : delta p L (delta p L F) = 0 := by
  funext α
  change delta p L (delta p L F) α = (0 : V)
  rw [delta_twice_apply]
  exact cancel_double_sum (fun i j => term p L i (term p L j F) α)
    (fun i => diagonal_term p L hp hn F α i)
    (fun i j hij => mixed_term p L hc F α i j hij)

end RankCriteria.KoszulSquare

end
