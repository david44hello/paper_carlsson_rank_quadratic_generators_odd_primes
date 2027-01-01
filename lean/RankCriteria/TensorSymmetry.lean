-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorEntry

@[expose] public section
noncomputable section

namespace RankCriteria.TensorSymmetry

open Module

open TensorEntry
variable {k A J : Type*} [Field k] [Fintype A] [Fintype J] [DecidableEq J]

theorem permute (t u : Matrix A A k) (σ : Equiv.Perm J) (f : A → (J → A) → k)
    (a : A) (x : J → A) :
    operate J t u (fun b y => f b (y ∘ σ)) a x = operate J t u f a (x ∘ σ) := by
  change (∑ c, t a c * ∑ y, power J u y x * f c (y ∘ σ)) =
    ∑ c, t a c * ∑ y, power J u y (x ∘ σ) * f c y
  apply Finset.sum_congr rfl
  intro c _
  refine congrArg (fun z : k => t a c * z) ?_
  let e : (J → A) ≃ (J → A) := Equiv.arrowCongr σ.symm (Equiv.refl A)
  rw [← Equiv.sum_comp e (fun y => power J u y (x ∘ σ) * f c y)]
  apply Finset.sum_congr rfl
  intro y _
  change power J u y x * f c (y ∘ σ) =
    power J u (y ∘ σ) (x ∘ σ) * f c (y ∘ σ)
  exact congrArg (fun z : k => z * f c (y ∘ σ))
    (Equiv.prod_comp σ (fun j => u (y j) (x j))).symm

theorem weight {ι : Type*} (w : A → ι → ℕ) (σ : Equiv.Perm J) (x : J → A) :
    total w (x ∘ σ) = total w x := by
  funext i
  exact Equiv.sum_comp σ (fun j => w (x j) i)

end RankCriteria.TensorSymmetry

end
