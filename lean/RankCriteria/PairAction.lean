-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorEntry

@[expose] public section
noncomputable section

namespace RankCriteria.PairAction

open Module

open TensorEntry
variable {k C A J X : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype X]

def contract (A : Type*) (Z : C →ₗ[k] (X → k)) :
    (A → X → k) →ₗ[k] (C →ₗ[k] (A → k)) :=
  { toFun F := LinearMap.pi fun b => ∑ x, (F b x) • ((LinearMap.proj x).comp Z)
    map_add' := by intro F G; ext c b; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro r F; ext c b; simp [Finset.mul_sum,mul_assoc] }

def twist (t : Matrix A A k) (back : End k C) : End k (C →ₗ[k] (A → k)) where
  toFun v := t.mulVecLin.comp (v.comp back)
  map_add' _ _ := by ext; simp [Matrix.mulVec_add]
  map_smul' _ _ := by intros; ext; simp

theorem formula (Z : C →ₗ[k] (X → k)) (F : A → X → k) (c : C) (b : A) :
    contract A Z F c b = ∑ x, F b x * Z c x := by
  simp [contract]

theorem action (Z : C →ₗ[k] ((J → A) → k)) (t u : Matrix A A k) (back : End k C)
    (h : ∀ c, Z (back c) = (power J u).mulVec (Z c)) (F : A → (J → A) → k) :
    contract A Z ((operate J t u - 1) F) = (twist t back - 1) (contract A Z F) := by
  have heq : contract A Z (operate J t u F) = twist t back (contract A Z F) := by
    ext c b
    rw [formula]
    change (∑ x, (∑ a, t b a * ∑ y, power J u y x * F a y) * Z c x) =
      ∑ a, t b a * contract A Z F (back c) a
    simp only [formula, h, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring
  change contract A Z (operate J t u F - F) =
    twist t back (contract A Z F) - contract A Z F
  rw [map_sub, heq]

end RankCriteria.PairAction

end
