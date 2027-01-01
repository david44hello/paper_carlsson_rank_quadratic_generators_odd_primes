-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.RowMinors

open Module

open MvPolynomial Matrix
variable {k ι m n : Type*} [Field k] [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]

theorem update {r : ℕ} (M : Matrix m n (MvPolynomial ι k))
    (S : Submodule k (MvPolynomial ι k))
    (h : ∀ (a : Fin r → m) (b : Fin r → n), (M.submatrix a b).det ∈ S)
    (a : Fin r → m) (b : Fin r → n) (i : Fin r) (u : m → k) :
    ((M.submatrix a b).updateRow i (fun j => ∑ x, C (u x) * M x (b j))).det ∈ S := by
  have hsmul (c : k) (p : MvPolynomial ι k) : c • p = C c * p :=
    Algebra.smul_def c p
  let D : (Fin r → MvPolynomial ι k) →ₗ[k] MvPolynomial ι k :=
    { toFun := fun v => ((M.submatrix a b).updateRow i v).det
      map_add' := by
        intro v w
        apply Matrix.det_updateRow_add
      map_smul' := by
        intro c v
        change ((M.submatrix a b).updateRow i (c • v)).det =
          c • ((M.submatrix a b).updateRow i v).det
        have hc : c • v = (C c : MvPolynomial ι k) • v := by
          funext j
          simp only [Pi.smul_apply, smul_eq_mul, hsmul]
        rw [hc, Matrix.det_updateRow_smul, hsmul] }
  let rows : m → Fin r → MvPolynomial ι k := fun x j => M x (b j)
  have hsum : (fun j => ∑ x, C (u x) * M x (b j)) =
      ∑ x, u x • rows x := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, rows, hsmul]
  rw [hsum]
  change D (∑ x, u x • rows x) ∈ S
  rw [map_sum]
  refine S.sum_mem fun x _ => ?_
  rw [map_smul]
  apply S.smul_mem
  have hx : (M.submatrix a b).updateRow i (rows x) =
      M.submatrix (Function.update a i x) b := by
    apply Matrix.ext
    intro p q
    change Function.update (fun s t : Fin r => M (a s) (b t)) i (rows x) p q =
      M (Function.update a i x p) (b q)
    by_cases hp : p = i
    · subst p
      simp [rows]
    · simp [hp]
  change ((M.submatrix a b).updateRow i (rows x)).det ∈ S
  rw [hx]
  exact h (Function.update a i x) b

end RankCriteria.RowMinors

end
