-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.IteratedLinear

@[expose] public section
noncomputable section

namespace RankCriteria.MinorTop

open Module

open MvPolynomial
variable {k ι : Type*} [Field k]

theorem leading {r : ℕ} (D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (A : Matrix (Fin r) (Fin r) (MvPolynomial ι k)) (M : Matrix (Fin r) (Fin r) k)
    (h : ∀ a b, D (A a b) = C (M a b)) :
    (D.toLinearMap ^ r) A.det = C ((r.factorial : k) * M.det) := by
  rw [Matrix.det_apply, Matrix.det_apply, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hp := IteratedLinear.leading D (fun i => A (σ i) i)
    (fun i => M (σ i) i) (fun i => h (σ i) i) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hp
  let z : ℤ := Equiv.Perm.sign σ
  change (D.toLinearMap ^ r) (z • ∏ i, A (σ i) i) =
    C ((r.factorial : k) * (z • ∏ i, M (σ i) i))
  rw [map_zsmul, mul_smul_comm, map_zsmul, hp]

end RankCriteria.MinorTop

end
