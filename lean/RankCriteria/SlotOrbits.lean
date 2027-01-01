-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SlotMaps

@[expose] public section
noncomputable section

namespace RankCriteria.SlotOrbits

open Module

open SlotMaps
variable {p : ℕ} [Fact p.Prime] {A : Type*}

private theorem rotation_pow_apply (x : ZMod p → A) (n : ℕ) (i : ZMod p) :
    (rotation p A ^ n) x i = x (i - (n : ZMod p)) := by
  induction n generalizing i with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ']
    change (rotation p A ^ n) x (i - 1) = x (i - (↑(n + 1) : ZMod p))
    rw [ih, Nat.cast_succ]
    exact congrArg x (by ring)

private theorem scale_pow_apply (a : (ZMod p)ˣ) (x : ZMod p → A)
    (n : ℕ) (i : ZMod p) :
    (scale A a ^ n) x i = x (a.val ^ n * i) := by
  induction n generalizing i with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ']
    change (scale A a ^ n) x (a.val * i) = x (a.val ^ (n + 1) * i)
    rw [ih, pow_succ, mul_assoc]

private theorem constant_of_translation (x : ZMod p → A) (d : ZMod p)
    (hd : d ≠ 0) (h : ∀ i, x (i + d) = x i) :
    x = pureRow p (x 0) := by
  have hm (n : ℕ) : x ((n : ZMod p) * d) = x 0 := by
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  funext i
  change x i = x 0
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] using hm (i / d).val

theorem cycles (p : ℕ) [Fact p.Prime] (A : Type*) (a : (ZMod p)ˣ) :
    rotation p A ^ p = 1 ∧ scale A a ^ (p-1) = 1 ∧
    (∀ x, rotation p A (scale A a x) = scale A a ((rotation p A ^ a.val.val) x)) ∧
    ∀ x, x ∉ Set.range (pureRow p : A → ZMod p → A) →
      Set.InjOn (fun j : ℕ => (rotation p A ^ j) x) (Finset.range p : Set ℕ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    funext i
    change (rotation p A ^ p) x i = x i
    rw [rotation_pow_apply, ZMod.natCast_self, sub_zero]
  · have ha : a.val ^ (p - 1) = 1 := by
      apply ZMod.pow_card_sub_one_eq_one
      exact a.ne_zero
    apply Equiv.ext
    intro x
    funext i
    change (scale A a ^ (p - 1)) x i = x i
    rw [scale_pow_apply, ha, one_mul]
  · intro x
    funext i
    change x (a.val * (i - 1)) = (rotation p A ^ a.val.val) x (a.val * i)
    rw [rotation_pow_apply, ZMod.natCast_zmod_val, mul_sub, mul_one]
  · intro x hx j hj k hk hjk
    have hj' : j < p := Finset.mem_range.mp hj
    have hk' : k < p := Finset.mem_range.mp hk
    have heq : (j : ZMod p) = (k : ZMod p) := by
      by_contra hne
      apply hx
      refine ⟨x 0, ?_⟩
      symm
      apply constant_of_translation x ((k : ZMod p) - (j : ZMod p))
        (sub_ne_zero.mpr (Ne.symm hne))
      intro i
      have hi := congrFun hjk (i + (k : ZMod p))
      change (rotation p A ^ j) x (i + (k : ZMod p)) =
        (rotation p A ^ k) x (i + (k : ZMod p)) at hi
      rw [rotation_pow_apply, rotation_pow_apply, add_sub_cancel_right] at hi
      rw [← add_sub_assoc]
      exact hi
    have hv := congrArg (fun t : ZMod p => t.val) heq
    simpa only [ZMod.val_natCast_of_lt hj', ZMod.val_natCast_of_lt hk'] using hv

end RankCriteria.SlotOrbits

end
