-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Triple

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
variable {n : ℕ}

/-- If the initial operator is invertible, conjugate the triple relations
into the simultaneous commutator relations. -/
theorem normalize (Z : Fin (n + 1) → End k T) (Q : Fin n → End k T)
    (h0 : IsUnit (Z 0))
    (htriple : ∀ (i : Fin n) (j l : Fin (n + 1)),
      Z j * Q i * Z l - Z l * Q i * Z j =
        (if i.succ = l then Z j else 0) - (if i.succ = j then Z l else 0)) :
    ∃ H V : Fin n → End k T,
      (∀ i j, H i * V j - V j * H i = if i = j then 1 else 0) ∧
      ∀ i j l, H i * (V j * V l - V l * V j) = 0 := by
  rcases h0 with ⟨u, hu⟩
  let U : End k T := ↑(u⁻¹)
  have hZU : Z 0 * U = 1 := by
    rw [← hu]
    exact u.val_inv
  let H : Fin n → End k T := fun i => Q i * Z 0
  let W : Fin (n + 1) → End k T := fun j => U * Z j
  let V : Fin n → End k T := fun j => W j.succ
  have hW0 : W 0 = 1 := by
    change U * Z 0 = 1
    rw [← hu]
    exact u.inv_val
  have hprod (i : Fin n) (j l : Fin (n + 1)) :
      W j * (H i * W l) = U * (Z j * Q i * Z l) := by
    dsimp only [W, H]
    rw [← mul_assoc (Q i * Z 0) U (Z l),
      mul_assoc (Q i) (Z 0) U, hZU, mul_one]
    simp only [mul_assoc]
  have hW (i : Fin n) (j l : Fin (n + 1)) :
      W j * (H i * W l) - W l * (H i * W j) =
        (if i.succ = l then W j else 0) -
        (if i.succ = j then W l else 0) := by
    rw [hprod, hprod, ← mul_sub, htriple, mul_sub]
    split_ifs <;> simp [W]
  have hc (i j : Fin n) :
      H i * V j - V j * H i = if i = j then 1 else 0 := by
    simpa [V, hW0] using hW i 0 j.succ
  refine ⟨H, V, hc, ?_⟩
  intro i j l
  have ht :
      V j * (H i * V l) - V l * (H i * V j) =
        (if i = l then V j else 0) -
        (if i = j then V l else 0) := by
    simpa [V] using hW i j.succ l.succ
  calc
    H i * (V j * V l - V l * V j) =
        (V j * (H i * V l) - V l * (H i * V j)) +
        (H i * V j - V j * H i) * V l -
        (H i * V l - V l * H i) * V j := by
          noncomm_ring
    _ = 0 := by
      rw [ht, hc i j, hc i l]
      split_ifs <;> noncomm_ring

end RankCriteria.Triple

end
