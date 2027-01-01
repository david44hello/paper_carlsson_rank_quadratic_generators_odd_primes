-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.FlagRows
public import RankCriteria.RowSpan
public import RankCriteria.Lowering

@[expose] public section
noncomputable section

namespace RankCriteria.FlagImages

open Module

open ExteriorRows Projection Lowering
variable {k G I D : Type*} [Field k] [AddCommGroup G] [Module k G]
    [AddCommGroup D] [Module k D] {r n : ℕ}
variable {Γ : Type*}

theorem estimate (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] G)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k G)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i))
    (E : Γ → List (Fin r ⊕ I) → G →ₗ[k] k)
    (hσ : Monotone σ)
    (hc : ∀ γ i xs, boundary (E γ) (fun x => f i (e x)) [] xs = 0) :
    finrank k ↥(⨆ a, (S n).map (remove E a)) ≤ triangularBound σ := by
  classical
  obtain ⟨hspan, hflag⟩ := FlagRows.rows σ e f H S hH h0 hcut hg
  rw [RowSpan.images (remove E) _ _ hspan]
  let F := fun (i : Fin n) x => f i (e x)
  have eq : (fun t : Fin r × Fin r => remove E t.1 (f (σ t.2) (e (.inl t.2)))) =
      (fun t : Fin r × Fin r => output σ F E t.1 t.2) := by
    funext t γ l
    simp only [remove, LinearMap.pi_apply, output, F]
    split <;> rfl
  rw [eq]
  exact all_shifts σ F E hσ hflag hc

theorem estimate_one (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] G)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k G)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i))
    (E : List (Fin r ⊕ I) → G →ₗ[k] k)
    (hσ : Monotone σ)
    (hc : ∀ i xs, boundary E (fun x => f i (e x)) [] xs = 0) :
    finrank k ↥(⨆ a, (S n).map (removeOne E a)) ≤
      min (triangularBound σ) (Nat.choose (r + 1) 2 + (r - 1)) := by
  obtain ⟨hspan, hflag⟩ := FlagRows.rows σ e f H S hH h0 hcut hg
  rw [RowSpan.images (removeOne E) _ _ hspan]
  let F := fun (i : Fin n) x => f i (e x)
  have eq : (fun t : Fin r × Fin r => removeOne E t.1 (f (σ t.2) (e (.inl t.2)))) =
      (fun t : Fin r × Fin r => firstOrder σ F E t.1 t.2) := by
    funext t
    apply Prod.ext
    · rfl
    · funext j
      simp only [removeOne, LinearMap.prod_apply, Function.prod, LinearMap.pi_apply, firstOrder, F]
      split <;> rfl
  rw [eq]
  exact degree_one σ F E hσ hflag hc

end RankCriteria.FlagImages

end
