-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorEntry

@[expose] public section
noncomputable section

namespace RankCriteria.TopRow

open Module

open TensorEntry
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A] [DecidableEq A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fixed (w : A → ι → ℕ) (hw : ∀ a, (∑ i, w a i) ≤ p-1)
    (j : ι) (u : Matrix A A (ZMod p)) (hu : triangular w j u)
    (a : A) (ha : (∑ i, w a i) = p-1) :
    ∀ b, u a b = if b = a then 1 else 0 := by
  intro b
  split
  · next h => subst b; exact hu.1 _
  · next h =>
      by_contra hne
      have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu.2 a b hne (Ne.symm h) i)
      rw [Finset.sum_add_distrib] at hb
      simp [ha] at hb
      have := hw b
      omega

end RankCriteria.TopRow

end
