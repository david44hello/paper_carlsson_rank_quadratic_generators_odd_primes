-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.ExteriorRows
public import RankCriteria.Projection

@[expose] public section
noncomputable section

namespace RankCriteria.Lowering

open Module

open ExteriorRows Projection
variable {k G I : Type*} [Field k] [AddCommGroup G] [Module k G] {r n : ℕ}
variable {Γ : Type*}

private theorem later (σ : Fin r → Fin n) (hσ : Monotone σ) (a : Fin r)
    (i : Fin r ⊕ I) (hi : a.val < position i) : (σ a).val ≤ level σ i := by
  cases i with
  | inl j => exact hσ (show a ≤ j from le_of_lt hi)
  | inr _ => exact (σ a).isLt.le

theorem all_shifts (σ : Fin r → Fin n) (F : Fin n → (Fin r ⊕ I) → G)
    (E : Γ → List (Fin r ⊕ I) → G →ₗ[k] k)
    (hσ : Monotone σ)
    (hflag : ∀ i x, (i : Fin n).val < level σ (x : Fin r ⊕ I) →
      F i x ∈ prior k σ F i)
    (hc : ∀ γ i xs, boundary (E γ) (F i) [] xs = 0) :
    finrank k (commonOutput k (output σ F E)) ≤ triangularBound σ := by
  classical
  refine finrank_commonOutput_le k σ hσ _ ?_
  intro a b hab
  funext γ l
  change output σ F E a b γ l = 0
  unfold output
  split
  · next h =>
      apply vanishing σ F (E γ) hflag (hc γ) b
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hab
      · exact lt_of_lt_of_le hab (later σ hσ a i (h i hi))
  · rfl

theorem degree_one (σ : Fin r → Fin n) (F : Fin n → (Fin r ⊕ I) → G)
    (E : List (Fin r ⊕ I) → G →ₗ[k] k)
    (hσ : Monotone σ)
    (hflag : ∀ i x, (i : Fin n).val < level σ (x : Fin r ⊕ I) →
      F i x ∈ prior k σ F i)
    (hc : ∀ i xs, boundary E (F i) [] xs = 0) :
    finrank k (commonOutput k (firstOrder σ F E)) ≤
      min (triangularBound σ) (Nat.choose (r + 1) 2 + (r - 1)) := by
  refine finrank_commonOutput_degree_one_le k σ hσ _ ?_ ?_ ?_
  · intro a b hab
    apply Prod.ext
    · funext i
      apply vanishing σ F E hflag hc b
      simp [level, hab, (σ b).isLt]
    · funext j
      change (if a < j then E [.inl a,.inl j] (F (σ b) (.inl b)) else 0) = 0
      split
      · next h =>
          have hj := lt_of_lt_of_le hab (hσ h.le)
          apply vanishing σ F E hflag hc b
          simp [level, hab, hj]
      · rfl
  · intro a b hab
    left
    funext i
    apply symmetry σ F E hflag hc a b hab
    simp [level, (σ b).isLt]
  · intro a b i hi
    have h : ¬ a < i := by omega
    simp [firstOrder, h]

end RankCriteria.Lowering

end
