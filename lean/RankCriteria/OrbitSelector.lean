-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitSelector

open Module

variable {k C Γ ι : Type*} [DecidableEq ι] [Field k] [AddCommGroup C] [Module k C]

theorem choose (p : ℕ) [Fact p.Prime] (e : Basis Γ k C) (f : ι → End k C)
    (b : ι → Γ → Γ) (hf : ∀ i x, f i (e x) = e (b i x))
    (r : ι → Γ → ZMod p)
    (h : ∀ i j x, r i (b j x) = if i = j then r i x - 1 else r i x)
    (hp : ∀ i, f i ^ p = 1) (i : ι) :
    ∃ P : End k C, (∑ j ∈ Finset.range p, f i ^ (p-j) * P * f i ^ j) = 1 ∧
      ∀ j, j ≠ i → Commute P (f j) := by
  let P : End k C := e.constr k (fun x => if r i x = 0 then e x else 0)
  have hP (x : Γ) : P (e x) = if r i x = 0 then e x else 0 := by
    simp [P]
  have horbit (n : ℕ) (x : Γ) :
      ∃ y : Γ, (f i ^ n) (e x) = e y ∧ r i y = r i x - (n : ZMod p) := by
    induction n with
    | zero =>
      exact ⟨x, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, hry⟩ := ih
      refine ⟨b i y, ?_, ?_⟩
      · rw [pow_succ', Module.End.mul_apply, hy, hf]
      · rw [h, if_pos rfl, hry, Nat.cast_succ]
        abel
  refine ⟨P, ?_, ?_⟩
  · apply e.ext
    intro x
    have hm : (r i x).val < p := ZMod.val_lt (r i x)
    rw [LinearMap.sum_apply]
    rw [Finset.sum_eq_single_of_mem (r i x).val (Finset.mem_range.mpr hm)]
    · obtain ⟨y, hy, hry⟩ := horbit (r i x).val x
      have hy0 : r i y = 0 := by
        rw [hry, ZMod.natCast_zmod_val, sub_self]
      rw [Module.End.mul_apply, Module.End.mul_apply, hy, hP, if_pos hy0,
        ← hy, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hm.le, hp]
    · intro j hj hne
      obtain ⟨y, hy, hry⟩ := horbit j x
      have hy0 : r i y ≠ 0 := by
        intro hzero
        have heq : r i x = (j : ZMod p) :=
          sub_eq_zero.mp (hry.symm.trans hzero)
        apply hne
        calc
          j = (j : ZMod p).val :=
            (ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)).symm
          _ = (r i x).val := congrArg ZMod.val heq.symm
      rw [Module.End.mul_apply, Module.End.mul_apply, hy, hP, if_neg hy0, map_zero]
  · intro j hji
    show P * f j = f j * P
    apply e.ext
    intro x
    rw [Module.End.mul_apply, Module.End.mul_apply, hf, hP, hP, h, if_neg (Ne.symm hji)]
    by_cases hx : r i x = 0 <;> simp [hx, hf]

end RankCriteria.OrbitSelector

end
