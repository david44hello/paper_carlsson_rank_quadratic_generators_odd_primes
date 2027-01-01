-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorBase
public import RankCriteria.TensorCommute

@[expose] public section
noncomputable section

namespace RankCriteria.TensorMu

open Module

open TensorEntry SlotMaps Rotation CyclicProjection EndpointBasis
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A] [DecidableEq A]

private theorem atom_eq (p : ℕ) [Fact p.Prime] (A : Type*) [DecidableEq A] :
    (fun a : A => atom (ZMod p) (pureRow p a)) = TensorBase.diagonal p A := by
  funext b x
  simp [atom,TensorBase.diagonal]

theorem pure (t u : Matrix A A (ZMod p)) (h : t * u = 1) (b c : A) :
    (operate (ZMod p) t u - 1) (fun a => atom (ZMod p) (pureRow p a)) b (pureRow p c) = 0 := by
  rw [atom_eq]
  exact sub_eq_zero.mpr (TensorBase.fixed t u h c b)

theorem orbit (t u : Matrix A A (ZMod p)) (b : A) (x : ZMod p → A) :
    (∑ j ∈ Finset.range p, (operate (ZMod p) t u - 1)
      (fun a => atom (ZMod p) (pureRow p a)) b ((rotation p A ^ j) x)) = 0 := by
  classical
  let ρ := rotation p A
  let D := operate (ZMod p) t u - 1
  let F := fun a : A => atom (ZMod p) (pureRow p a)
  have he : each A (pull (ZMod p) ρ) F = F := by
    funext a y
    change atom (ZMod p) (pureRow p a) (ρ y) = atom (ZMod p) (pureRow p a) y
    have hρ : ρ (pureRow p a) = pureRow p a := rfl
    unfold atom
    by_cases hy : y = pureRow p a
    · rw [if_pos (hy ▸ hρ : ρ y = pureRow p a),if_pos hy]
    · rw [if_neg (fun h => hy (ρ.injective (h.trans hρ.symm))),if_neg hy]
  have hc : Commute D (each A (pull (ZMod p) ρ)) :=
    TensorCommute.generator t u ρ (Equiv.subRight (1:ZMod p)) (fun _ => rfl)
  have hfix : each A (pull (ZMod p) ρ) (D F) = D F :=
    (LinearMap.congr_fun hc.eq.symm F).trans (congrArg D he)
  have horb (j : ℕ) : D F b ((ρ^j) x) = D F b x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact (congrFun (congrFun hfix b) _).trans ih
  change (∑ j ∈ Finset.range p, D F b ((ρ^j) x)) = 0
  simp only [horb, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul]

end RankCriteria.TensorMu

end
