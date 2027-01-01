-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ChangeSlot

open Module

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}

/-- If two evaluations differ, some single slot change still has nonzero
effect, with the other slots at one of the two endpoints. -/
theorem change (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W) (v w : Fin s → V)
    (h : M v ≠ M w) :
    ∃ (i : Fin s) (z : Fin s → V), (∀ j, z j = v j ∨ z j = w j) ∧
      M (Function.update z i (v i - w i)) ≠ 0 := by
  by_contra! hh
  let f (A : Finset (Fin s)) := fun i => if i ∈ A then v i else w i
  have same (A : Finset (Fin s)) : M (f A) = M w := by
    induction A using Finset.induction_on with
    | empty => simp [f]
    | @insert i A hi ih =>
      have h₁ : Function.update (f A) i (v i) = f (insert i A) := by
        ext j
        by_cases e : j = i <;> simp [e, f]
      have h₂ : Function.update (f A) i (w i) = f A := by
        ext j
        by_cases e : j = i <;> simp [e, f, hi]
      have hz := hh i (f A) (by intro j; unfold f; split <;> simp)
      change M.toLinearMap (f A) i (v i - w i) = 0 at hz
      rw [map_sub, sub_eq_zero] at hz
      change M (Function.update (f A) i (v i)) = M (Function.update (f A) i (w i)) at hz
      rw [h₁,h₂] at hz
      exact hz.trans ih
  exact h (by simpa [f] using same Finset.univ)

end RankCriteria.ChangeSlot

end
