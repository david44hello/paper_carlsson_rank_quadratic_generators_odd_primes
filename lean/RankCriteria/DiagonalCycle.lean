-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.DiagonalChange
public import RankCriteria.SlotOrbits
public import RankCriteria.TensorEntry
public import RankCriteria.Rotation

@[expose] public section
noncomputable section

namespace RankCriteria.DiagonalCycle

open Module

open SlotMaps TensorEntry
variable {p : ℕ} [Fact p.Prime] {A Γ C D : Type*} [Fintype A]
    [AddCommGroup C] [Module (ZMod p) C] [AddCommGroup D] [Module (ZMod p) D]
open DiagonalChange Rotation

private theorem rotation_commute (t : Matrix A A (ZMod p)) :
    Commute (pull (ZMod p) (rotation p A).symm)
      (TensorEntry.power (ZMod p) t).mulVecLin := by
  let e : Equiv.Perm (ZMod p) :=
    { toFun := fun j => j + 1
      invFun := fun j => j - 1
      left_inv := by intro j; simp
      right_inv := by intro j; simp }
  let σ : Equiv.Perm (ZMod p → A) :=
    Equiv.arrowCongr e.symm (Equiv.refl A)
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro v
  funext x
  change (∑ y : ZMod p → A, (∏ j : ZMod p, t (x (e j)) (y j)) * v y) =
    ∑ y : ZMod p → A, (∏ j : ZMod p, t (x j) (y j)) * v (σ y)
  symm
  refine Fintype.sum_equiv σ _ _ ?_
  intro y
  exact congrArg (fun z : ZMod p => z * v (σ y))
    (Equiv.prod_comp e (fun j => t (x j) (y j))).symm

private theorem rotation_power_one (a : (ZMod p)ˣ) (A : Type*) [Fintype A] :
    pull (ZMod p) (rotation p A).symm ^ p = 1 := by
  have hrot : ((rotation p A).symm : Equiv.Perm (ZMod p → A)) ^ p = 1 := by
    change (rotation p A)⁻¹ ^ p = 1
    rw [inv_pow, (SlotOrbits.cycles p A a).1, inv_one]
  apply LinearMap.ext
  intro v
  funext x
  exact (Rotation.power (rotation p A).symm p v x).trans
    (congrArg (fun τ : Equiv.Perm (ZMod p → A) => v (τ x)) hrot)

private theorem periodic_map (R : End (ZMod p) D) (S : End (ZMod p) C)
    (W : D →ₗ[ZMod p] C) (h : ∀ v, W (R v) = S (W v)) :
    ∀ j v, W (periodic p R j v) = periodic p S j (W v) := by
  have hsub : ∀ v, W ((R - 1) v) = (S - 1) (W v) := by
    intro v
    change W (R v - v) = S (W v) - W v
    rw [map_sub, h]
  have hpow : ∀ (n : ℕ) (v : D),
      W (((R - 1) ^ n) v) = ((S - 1) ^ n) (W v) := by
    intro n
    induction n with
    | zero =>
        intro v
        simp
    | succ n ih =>
        intro v
        rw [pow_succ, pow_succ]
        change W (((R - 1) ^ n) ((R - 1) v)) =
          ((S - 1) ^ n) ((S - 1) (W v))
        rw [ih, hsub]
  intro j v
  by_cases hj : Even j
  · simpa only [periodic, if_pos hj] using hsub v
  · simpa only [periodic, if_neg hj] using hpow (p - 1) v

theorem cycle {ι : Type*} (bd : End (ZMod p) C) (d R : End (ZMod p) D)
    (f : ι → End (ZMod p) C) (g : ι → End (ZMod p) D)
    (t : ι → Matrix A A (ZMod p)) (W : D →ₗ[ZMod p] ((ZMod p → A) → ZMod p))
    (hw : ∀ v, W (d v) = 0) (hr : ∀ v x, W (R v) (rotation p A x) = W v x)
    (hg : ∀ i v, W (g i v) = (TensorEntry.power (ZMod p) (t i)).mulVec (W v))
    (Δ : ℕ → C →ₗ[ZMod p] D) (N : ℕ) (hb : ∀ j, N < j → ∀ c, W (Δ j c) = 0)
    (hΔ : ∀ j i c, Δ j (f i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p R j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (a : (ZMod p)ˣ) :
    let S := pull (ZMod p) (rotation p A).symm
    ∃ Z : ℕ → C →ₗ[ZMod p] ((ZMod p → A) → ZMod p),
      (∀ j, Even j → ∀ c, Z j c = W (Δ j c)) ∧ (∀ j, N < j → Z j = 0) ∧
      (∀ j i c, Z j (f i c) = (TensorEntry.power (ZMod p) (t i)).mulVec (Z j c)) ∧
      (∀ c, Z 0 (bd c) = 0) ∧
      (∀ j c, changed p a.val.val S j (Z j c) = (-1:ZMod p)^j • Z (j+1) (bd c)) := by
  intro S
  let F : ℕ → C →ₗ[ZMod p] ((ZMod p → A) → ZMod p) :=
    fun j => W.comp (Δ j)
  let G : ι → End (ZMod p) ((ZMod p → A) → ZMod p) :=
    fun i => (TensorEntry.power (ZMod p) (t i)).mulVecLin
  have ha : (a.val.val : ZMod p) ≠ 0 := by
    rw [ZMod.natCast_zmod_val]
    exact a.ne_zero
  have hS : S ^ p = 1 := rotation_power_one a A
  have hG : ∀ i, Commute S (G i) := by
    intro i
    exact rotation_commute (t i)
  have hWR : ∀ v, W (R v) = S (W v) := by
    intro v
    funext x
    change W (R v) x = W v ((rotation p A).symm x)
    simpa only [Equiv.apply_symm_apply] using hr v ((rotation p A).symm x)
  have hper : ∀ j v, W (periodic p R j v) = periodic p S j (W v) :=
    periodic_map R S W hWR
  have hF : ∀ j i c, F j (f i c) = G i (F j c) := by
    intro j i c
    change W (Δ j (f i c)) =
      (TensorEntry.power (ZMod p) (t i)).mulVec (W (Δ j c))
    rw [hΔ, hg]
  have hF0 : ∀ c, (0 : End (ZMod p) ((ZMod p → A) → ZMod p)) (F 0 c) =
      F 0 (bd c) := by
    intro c
    change 0 = W (Δ 0 (bd c))
    rw [← hc c, hw]
  have hFz : ∀ j c,
      (0 : End (ZMod p) ((ZMod p → A) → ZMod p)) (F (j+1) c) =
        periodic p S j (F j c) + (-1:ZMod p)^(j+1) • F (j+1) (bd c) := by
    intro j c
    have h := congrArg W (hz j c)
    rw [hw, map_add, map_smul, hper] at h
    exact h
  obtain ⟨Z, heven, hzero, hequiv, hcZ, hzZ⟩ :=
    DiagonalChange.adjust p a.val.val ha S hS 0
      (by simp [Commute, SemiconjBy]) G hG f bd F hF hF0 hFz
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj c
    change Z j c = F j c
    rw [heven j hj]
  · intro j hj
    apply LinearMap.ext
    intro c
    exact hzero j c (hb j hj c)
  · intro j i c
    exact hequiv j i c
  · intro c
    exact (hcZ c).symm
  · intro j c
    have h : (0 : (ZMod p → A) → ZMod p) =
        changed p a.val.val S j (Z j c) +
          (-1:ZMod p)^(j+1) • Z (j+1) (bd c) := hzZ j c
    rw [pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h.symm

end RankCriteria.DiagonalCycle

end
