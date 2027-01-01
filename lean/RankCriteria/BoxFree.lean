-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MultiBox

@[expose] public section
noncomputable section

namespace RankCriteria.BoxFree

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]

private def point (b : Box p s ι) (i : ι) : ZMod p :=
  -(weight b i : ZMod p)

private lemma point_val (b : Box p s ι) (i : ι) :
    (-point b i).val = weight b i := by
  unfold point
  rw [neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact (b.val i).isLt

private lemma diagonal (b : Box p s ι) :
    basisFun b (point b) ≠ 0 := by
  unfold basisFun
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i _
  by_cases hi : weight b i = 0
  · rw [digit, if_pos hi]
    exact one_ne_zero
  · rw [digit, if_neg hi, point_val, Nat.choose_self, Nat.cast_one]
    exact neg_ne_zero.mpr one_ne_zero

private lemma weight_le_of_entry_ne_zero {b c : Box p s ι}
    (h : basisFun c (point b) ≠ 0) (i : ι) :
    weight c i ≤ weight b i := by
  by_contra hle
  have hi : weight b i < weight c i := lt_of_not_ge hle
  have hn : weight c i ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hi)
  apply h
  unfold basisFun
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [digit, if_neg hn, point_val, Nat.choose_eq_zero_of_lt hi,
    Nat.cast_zero, neg_zero]

private lemma box_eq_of_le {b c : Box p s ι}
    (h : ∀ i, weight c i ≤ weight b i)
    (hs : (∑ i, weight b i) ≤ ∑ i, weight c i) :
    c = b := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change weight c i = weight b i
  apply le_antisymm (h i)
  by_contra hi
  have hlt : (∑ j, weight c j) < ∑ j, weight b j :=
    Finset.sum_lt_sum (fun j _ => h j)
      ⟨i, Finset.mem_univ i, lt_of_not_ge hi⟩
  exact (not_lt_of_ge hs) hlt

theorem independent (p s : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LinearIndependent (ZMod p) (fun b : Box p s ι => basisFun b) := by
  classical
  apply linearIndependent_iff'.mpr
  intro t f hf a ha
  by_contra hfa
  let u := t.filter (fun c => f c ≠ 0)
  have hu : u.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨ha, hfa⟩⟩
  obtain ⟨b, hb, hmin⟩ :=
    Finset.exists_min_image u (fun c => ∑ i, weight c i) hu
  obtain ⟨hbt, hfb⟩ := Finset.mem_filter.mp hb
  have heval : (∑ c ∈ t, f c * basisFun c (point b)) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using congrFun hf (point b)
  rw [Finset.sum_eq_single b] at heval
  · exact (mul_ne_zero hfb (diagonal b)) heval
  · intro c hc hcb
    by_cases hfc : f c = 0
    · rw [hfc, zero_mul]
    · have hcu : c ∈ u := Finset.mem_filter.mpr ⟨hc, hfc⟩
      have hzero : basisFun c (point b) = 0 := by
        by_contra hne
        exact hcb (box_eq_of_le (weight_le_of_entry_ne_zero hne) (hmin c hcu))
      rw [hzero, mul_zero]
  · intro hbt'
    exact (hbt' hbt).elim

end RankCriteria.BoxFree

end
