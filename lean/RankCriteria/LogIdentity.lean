-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LogAction

@[expose] public section
noncomputable section

namespace RankCriteria.LogIdentity

open Module

open RankCriteria.LogAction
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

private theorem logOp_commute (p : ℕ) (g : (End k T)ˣ) (X : End k T)
    (h : Commute g.val X) : Commute (logOp p g) X := by
  have hx : Commute (g.val - 1) X := by
    change (g.val - 1) * X = X * (g.val - 1)
    rw [sub_mul, one_mul, mul_sub, mul_one, h.eq]
  change logOp p g * X = X * logOp p g
  unfold logOp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [smul_mul_assoc, mul_smul_comm, (hx.pow_left (n + 1)).eq]

theorem commute (p : ℕ) (g u : (End k T)ˣ) (hgu : Commute g.val u.val) :
    Commute (logOp p g) (logOp p u) := by
  exact logOp_commute p g (logOp p u)
    (logOp_commute p u g.val hgu.symm).symm

private theorem insert_sub (x A B : End k T) (n : ℕ) :
    RankCriteria.LogAction.insert x (A - B) n =
      RankCriteria.LogAction.insert x A n -
        RankCriteria.LogAction.insert x B n := by
  induction n with
  | zero =>
    simp [RankCriteria.LogAction.insert]
  | succ n ih =>
    simp only [RankCriteria.LogAction.insert, ih, sub_mul, mul_sub]
    abel

private theorem insert_smul (x A : End k T) (c : k) (n : ℕ) :
    RankCriteria.LogAction.insert x (c • A) n =
      c • RankCriteria.LogAction.insert x A n := by
  induction n with
  | zero =>
    simp [RankCriteria.LogAction.insert]
  | succ n ih =>
    simp only [RankCriteria.LogAction.insert, ih, smul_mul_assoc,
      mul_smul_comm, smul_add]

theorem transport_sub (p : ℕ) (g : (End k T)ˣ) (A B : End k T) :
    transport p g (A - B) = transport p g A - transport p g B := by
  unfold transport
  simp only [sub_mul, insert_sub, smul_sub, Finset.sum_sub_distrib]

theorem transport_smul (p : ℕ) (g : (End k T)ˣ) (c : k) (A : End k T) :
    transport p g (c • A) = c • transport p g A := by
  unfold transport
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [smul_mul_assoc, insert_smul]
  exact smul_comm _ _ _

private theorem insert_commutator (x H : End k T) (n : ℕ) :
    RankCriteria.LogAction.insert x (x * H - H * x) n =
      x^n * H - H * x^n := by
  induction n with
  | zero =>
    simp [RankCriteria.LogAction.insert]
  | succ n ih =>
    rw [RankCriteria.LogAction.insert, ih, sub_mul, mul_sub, pow_succ' x n]
    simp only [mul_assoc]
    abel

theorem commutator (p : ℕ) (g : (End k T)ˣ) (H : End k T) :
    logOp p g * H - H * logOp p g = transport p g (diff g H) := by
  have hd : diff g H * g.val =
      (g.val - 1) * H - H * (g.val - 1) := by
    unfold diff
    rw [sub_mul, mul_assoc (g.val * H) g.inv g.val, g.inv_val,
      mul_one, sub_mul, one_mul, mul_sub, mul_one]
    abel
  unfold logOp transport
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [hd, insert_commutator, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem insert_commuting (x y : End k T) (h : Commute x y) (n : ℕ) :
    RankCriteria.LogAction.insert x y (n + 1) =
      ((n + 1 : ℕ) : k) • (x^n * y) := by
  induction n with
  | zero =>
    simp [RankCriteria.LogAction.insert]
  | succ n ih =>
    change RankCriteria.LogAction.insert x y ((n + 1) + 1) =
      (((n + 1) + 1 : ℕ) : k) • (x^(n + 1) * y)
    rw [RankCriteria.LogAction.insert, ih, (h.pow_left (n + 1)).eq.symm,
      mul_smul_comm, ← mul_assoc, ← pow_succ' x n,
      Nat.cast_add (n + 1) 1, Nat.cast_one, add_smul, one_smul, add_comm]

private theorem alternating_sum (x : End k T) (m : ℕ) :
    (∑ n ∈ Finset.range m, (-1 : k)^n • (x^n * (x + 1))) =
      1 - (-1 : k)^m • x^m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, mul_add, mul_one, smul_add,
      pow_succ (-1 : k) m, pow_succ x m, mul_neg_one, neg_smul]
    abel

theorem transport_one (p : ℕ) [Fact p.Prime] [CharP k p] (g : (End k T)ˣ)
    (hn : (g.val - 1) ^ (p-1) = 0) :
    transport p g (1 : End k T) = 1 := by
  let x : End k T := g.val - 1
  have hx : Commute x g.val := by
    change (g.val - 1) * g.val = g.val * (g.val - 1)
    rw [sub_mul, one_mul, mul_sub, mul_one]
  have hxg : x + 1 = g.val := sub_add_cancel _ _
  calc
    transport p g (1 : End k T) =
        ∑ n ∈ Finset.range (p - 1), (-1 : k)^n • (x^n * g.val) := by
      unfold transport
      refine Finset.sum_congr rfl ?_
      intro n hmem
      have hlt : n + 1 < p := by
        have hbound := Finset.mem_range.mp hmem
        omega
      have hnz : ((n + 1 : ℕ) : k) ≠ 0 := by
        intro hz
        have hdvd : p ∣ n + 1 :=
          (CharP.cast_eq_zero_iff k p (n + 1)).mp hz
        exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd (Nat.succ_pos n) hdvd)
      rw [one_mul, insert_commuting x g.val hx n, smul_smul,
        coefficient, div_mul_cancel₀ _ hnz]
    _ = 1 - (-1 : k)^(p - 1) • x^(p - 1) := by
      simpa only [hxg] using alternating_sum x (p - 1)
    _ = 1 := by
      change x ^ (p - 1) = 0 at hn
      rw [hn, smul_zero, sub_zero]

end RankCriteria.LogIdentity

end
