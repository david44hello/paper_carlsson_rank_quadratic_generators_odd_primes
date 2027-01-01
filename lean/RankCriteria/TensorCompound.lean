-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorEntry

@[expose] public section
noncomputable section

namespace RankCriteria.TensorCompound

open Module

open TensorEntry
variable {k A J : Type*} [Field k] [Fintype A] [Fintype J] [DecidableEq J]
variable [DecidableEq A]

theorem product (J : Type*) [Fintype J] [DecidableEq J] (t u : Matrix A A k) :
    power J (t*u) = power J t * power J u := by
  ext y x
  simp only [power, Matrix.of_apply, Matrix.mul_apply]
  first
  | simpa only [Finset.prod_mul_distrib] using
      (Fintype.prod_sum (fun (j : J) (a : A) => t (y j) a * u a (x j)))
  | simpa [Finset.prod_mul_distrib] using
      (Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset A))
        (fun (j : J) (a : A) => t (y j) a * u a (x j)))

private theorem power_one (J : Type*) [Fintype J] [DecidableEq J]
    (A k : Type*) [Fintype A] [DecidableEq A] [Field k] :
    power J (1 : Matrix A A k) = 1 := by
  ext y x
  simp only [power, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst x
    simp
  · rw [if_neg h]
    have hn : ¬ ∀ j, y j = x j := fun e => h (funext e)
    obtain ⟨j, hj⟩ := not_forall.mp hn
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact if_neg hj

private theorem operate_matrix (J : Type*) [Fintype J] [DecidableEq J]
    (t u : Matrix A A k) (F : A → (J → A) → k) :
    Matrix.of (operate J t u F) = t * (Matrix.of F * power J u) := by
  ext b x
  change (∑ c, t b c * ∑ y, power J u y x * F c y) =
    (t * (Matrix.of F * power J u)) b x
  simp only [Matrix.mul_apply, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (fun a : k => t b c * a)
  apply Finset.sum_congr rfl
  intro y _
  exact mul_comm _ _

theorem identity (J : Type*) [Fintype J] [DecidableEq J] (A k : Type*) [Fintype A] [DecidableEq A] [Field k] :
    operate J (1 : Matrix A A k) 1 = 1 := by
  apply LinearMap.ext
  intro F
  change Matrix.of (operate J (1 : Matrix A A k) 1 F) = Matrix.of F
  rw [operate_matrix, power_one, Matrix.mul_one, Matrix.one_mul]

theorem compose (J : Type*) [Fintype J] [DecidableEq J] (t u v z : Matrix A A k) :
    operate J t u * operate J v z = operate J (t*v) (z*u) := by
  apply LinearMap.ext
  intro F
  change Matrix.of (operate J t u (operate J v z F)) =
    Matrix.of (operate J (t*v) (z*u) F)
  simp only [operate_matrix, product, Matrix.mul_assoc]

end RankCriteria.TensorCompound

end
