-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MultiBox

@[expose] public section
noncomputable section

namespace RankCriteria.BoxFunction

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]

private lemma choose_increment (n : ℕ) (hn : 0 < n) (hp : n < p)
    (x : ZMod p) :
    ((x + 1).val.choose n : ZMod p) = ((x.val + 1).choose n : ZMod p) := by
  have hv : (x + 1).val = (x.val + 1) % p := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [hv]
  by_cases h : x.val + 1 < p
  · rw [Nat.mod_eq_of_lt h]
  · have he : x.val + 1 = p := by
      have hx := x.val_lt
      omega
    rw [he, Nat.mod_self, Nat.choose_eq_zero_of_lt hn, Nat.cast_zero]
    symm
    apply (CharP.cast_eq_zero_iff (ZMod p) p _).2
    apply (Fact.out : p.Prime).dvd_choose_self <;> omega

theorem difference (n : ℕ) (hn : n < p) (x : ZMod p) :
    digit n (x+1) = digit n x + coeff p n * digit (n-1) x := by
  cases n with
  | zero => simp [digit, coeff]
  | succ m =>
    rw [digit, if_neg (Nat.succ_ne_zero m),
      choose_increment m.succ (Nat.succ_pos m) hn x,
      Nat.choose_succ_succ, Nat.cast_add]
    cases m with
    | zero =>
      simp [digit, coeff] <;> ring
    | succ k =>
      have hk : k.succ.succ ≠ 1 := by omega
      simp [digit, coeff, hk] <;> ring

private lemma basisFun_split (i : ι) (b : Box p s ι) (x : ι → ZMod p) :
    basisFun b x = digit (weight b i) (-x i) *
      ∏ j ∈ Finset.univ.erase i, digit (weight b j) (-x j) := by
  unfold basisFun
  exact (Finset.mul_prod_erase Finset.univ
    (fun j => digit (weight b j) (-x j)) (Finset.mem_univ i)).symm

private lemma forward_sum (i : ι) (b : Box p s ι) (x : ι → ZMod p) :
    (∑ c : Box p s ι, forward p s i c b * basisFun c x) =
      basisFun b x + coeff p (weight b i) * basisFun (lower i b) x := by
  simp [forward, step, Matrix.add_apply, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul]

theorem translate (i : ι) (b : Box p s ι) (x : ι → ZMod p) :
    basisFun b (x - Pi.single i 1) =
      ∑ c : Box p s ι, forward p s i c b * basisFun c x := by
  have hx : -((x - Pi.single i 1 : ι → ZMod p) i) = -x i + 1 := by
    rw [Pi.sub_apply, Pi.single_eq_same]
    ring
  have hl : weight (lower i b) i = weight b i - 1 := by
    simp [lower, weight]
  have hshift :
      (∏ j ∈ Finset.univ.erase i,
        digit (weight b j) (-((x - Pi.single i 1 : ι → ZMod p) j))) =
      ∏ j ∈ Finset.univ.erase i, digit (weight b j) (-x j) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [Pi.sub_apply, Pi.single_eq_of_ne hji, sub_zero]
  have hrest :
      (∏ j ∈ Finset.univ.erase i,
        digit (weight (lower i b) j) (-x j)) =
      ∏ j ∈ Finset.univ.erase i, digit (weight b j) (-x j) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [lower, weight, hji]
  rw [forward_sum i b x, basisFun_split i b (x - Pi.single i 1),
    basisFun_split i b x, basisFun_split i (lower i b) x,
    hx, hl, hshift, hrest,
    difference (weight b i) (b.val i).isLt (-x i), add_mul, mul_assoc]

end RankCriteria.BoxFunction

end
