-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.VerticalPair
public import RankCriteria.PowerProjection
public import RankCriteria.PairAction
public import RankCriteria.GradedDescent

@[expose] public section
noncomputable section

namespace RankCriteria.ShiftRows

open Module

open TensorEntry SlotMaps Rotation CyclicData CyclicStage KoszulRows KoszulSpike EndpointBasis
open PairAction GradedDescent DiagonalChange
variable {ι C A : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    [AddCommGroup C] [Module (ZMod p) C] [Fintype A] [DecidableEq A]

private theorem pair (a : ℕ) (j : ℕ) (v r : (ZMod p → A) → ZMod p) :
    (∑ x, differential (ZMod p) p a (rotation p A) j r x * v x) =
      ∑ x, r x * changed p a (pull (ZMod p) (rotation p A).symm) j v x := by
  refine VerticalPair.adjoint p a (rotation p A) _ LinearMap.id ?_ j v r
  intro w x
  change w ((rotation p A).symm (rotation p A x)) = w x
  rw [Equiv.symm_apply_apply]

private theorem incoming (a : ℕ) (v : (ZMod p → A) → ZMod p) (b : A) :
    changed p a (pull (ZMod p) (rotation p A).symm) 1 v (pureRow p b) = 0 := by
  have h (j : ℕ) : ((rotation p A).symm ^ j) (pureRow p b) = pureRow p b := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih]
      rfl
  simp [changed,CyclicNorm.norm,LinearMap.sum_apply,Finset.sum_apply,Rotation.power,h,nsmul_eq_mul]

theorem shift (a : ℕ) (bd : End (ZMod p) C)
    (Z : ℕ → C →ₗ[ZMod p] ((ZMod p → A) → ZMod p))
    (hc : ∀ c, Z 0 (bd c) = 0)
    (hz : ∀ j c, changed p a (pull (ZMod p) (rotation p A).symm) j (Z j c) =
      (-1:ZMod p)^j • Z (j+1) (bd c)) (m : ℕ) (hm : Even m) :
    (∀ c b, Z m (bd c) (pureRow p b) = 0) ∧
    ∀ j c r, (∑ x, differential (ZMod p) p a (rotation p A) j r x * Z (m+j) c x) =
      (-1:ZMod p)^j * ∑ x, r x * Z (m+(j+1)) (bd c) x := by
  have hper (j : ℕ) (c : C) :
      changed p a (pull (ZMod p) (rotation p A).symm) j (Z (m+j) c) =
        (-1:ZMod p)^j • Z (m+(j+1)) (bd c) := by
    have h := hz (m+j) c
    have e : Even (m+j) ↔ Even j := by simp [Nat.even_add,hm]
    simp only [changed,e,pow_add,hm.neg_one_pow,one_mul,Nat.add_assoc] at h ⊢
    exact h
  constructor
  · intro c b
    rcases hm with ⟨k,rfl⟩
    cases k with
    | zero => simp [hc]
    | succ k =>
      have h := hz (k+k+1) c
      have hn : ¬ Even (k+k+1) := by simp [Nat.even_add]
      have hh : changed p a (pull (ZMod p) (rotation p A).symm) (k+k+1) =
          changed p a (pull (ZMod p) (rotation p A).symm) 1 := by simp [changed,hn]
      rw [hh] at h
      have he := congrFun h (pureRow p b)
      rw [incoming] at he
      rw [show k.succ + k.succ = k+k+1+1 by omega]
      simpa using he.symm
  · intro j c r
    rw [pair,hper j c,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

end RankCriteria.ShiftRows

end
