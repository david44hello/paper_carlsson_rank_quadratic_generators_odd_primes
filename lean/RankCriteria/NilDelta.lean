-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.NilDelta

open Module

variable {k A W : Type*} [Field k] [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] [AddCommGroup W] [Module k W]

private lemma rank_identity {B : Type*} [AddCommGroup B] [Module k B]
    (L : End k A) (f : A →ₗ[k] B) :
    finrank k (LinearMap.range f) +
        finrank k (LinearMap.ker f ⊔ LinearMap.range L : Submodule k A) =
      finrank k A + finrank k (LinearMap.range (f.comp L)) := by
  let S : Submodule k A := LinearMap.range L
  let F : S →ₗ[k] B := f.comp S.subtype
  have hr : LinearMap.range F = LinearMap.range (f.comp L) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, congrArg f ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨L a, ⟨a, rfl⟩⟩, rfl⟩
  let e : ↥(LinearMap.ker F) ≃ₗ[k] ↥(LinearMap.ker f ⊓ S : Submodule k A) :=
    { toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := F.finrank_range_add_finrank_ker
  rw [hr, e.finrank_eq] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) S
  dsimp only [S] at h₂ h₃
  omega

/-- Compare rank drops after one step of the filtration by powers of L. -/
theorem rank_drop {B : Type*} [AddCommGroup B] [Module k B]
    (L : End k A) (f : A →ₗ[k] B) (g : A →ₗ[k] W)
    (h : LinearMap.ker g ≤ LinearMap.ker f) :
    finrank k (LinearMap.range f) + finrank k (LinearMap.range (g.comp L)) ≤
      finrank k (LinearMap.range (f.comp L)) + finrank k (LinearMap.range g) := by
  have hf := rank_identity L f
  have hg := rank_identity L g
  have hle : (LinearMap.ker g ⊔ LinearMap.range L : Submodule k A) ≤
      LinearMap.ker f ⊔ LinearMap.range L :=
    sup_le_sup h le_rfl
  have hdim := Submodule.finrank_mono hle
  omega

private lemma comp_pow_succ {B : Type*} [AddCommGroup B] [Module k B]
    (L : End k A) (f : A →ₗ[k] B) (i : ℕ) :
    (f.comp (L ^ i)).comp L = f.comp (L ^ (i + 1)) := by
  rw [pow_succ] <;> rfl

/-- Each step of the quotient filtration costs at least b+1 independent
steps of the original orbit filtration. -/
theorem bound (L : End k A) (M b : ℕ) (hL : L ^ M = 0)
    (f : A →ₗ[k] W) (U : Submodule k A)
    (h : ∀ j < M, ∀ a, f ((L ^ ((b+1)*j+b)) a) = 0 → (L ^ j) a ∈ U)
    (hmono : ∀ i j : ℕ, i ≤ j → LinearMap.ker (f.comp (L ^ i)) ≤ LinearMap.ker (f.comp (L ^ j))) :
    (b+1) * finrank k (A ⧸ U) ≤ finrank k (LinearMap.range f) := by
  let q : ℕ → ℕ := fun j =>
    finrank k (LinearMap.range (U.mkQ.comp (L ^ j)))
  let d : ℕ → ℕ := fun i =>
    finrank k (LinearMap.range (f.comp (L ^ i)))
  have step (j : ℕ) (hj : j < M) (i : ℕ) (hi : i ≤ b) :
      q j + d ((b+1)*j+i+1) ≤ q (j+1) + d ((b+1)*j+i) := by
    let r := (b+1)*j+i
    have hker : LinearMap.ker (f.comp (L ^ r)) ≤
        LinearMap.ker (U.mkQ.comp (L ^ j)) := by
      intro a ha
      have hx := hmono r ((b+1)*j+b) (add_le_add le_rfl hi) ha
      change f ((L ^ ((b+1)*j+b)) a) = 0 at hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply,
        ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact h j hj a hx
    have hd := rank_drop L (U.mkQ.comp (L ^ j)) (f.comp (L ^ r)) hker
    rw [comp_pow_succ L U.mkQ j, comp_pow_succ L f r] at hd
    exact hd
  have block (j : ℕ) (hj : j < M) (t : ℕ) (ht : t ≤ b+1) :
      t * q j + d ((b+1)*j+t) ≤ t * q (j+1) + d ((b+1)*j) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hprev := ih (by omega)
      have hnext := step j hj t (by omega)
      rw [Nat.succ_mul t (q j), Nat.succ_mul t (q (j+1))]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc] at hnext ⊢
      omega
  have total (j : ℕ) (hj : j ≤ M) :
      (b+1) * q 0 + d ((b+1)*j) ≤ (b+1) * q j + d 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hprev := ih (by omega)
      have hnext := block j (by omega) (b+1) le_rfl
      rw [Nat.mul_succ (b+1) j]
      omega
  have hq0 : q 0 = finrank k (A ⧸ U) := by
    have hr : LinearMap.range U.mkQ = ⊤ :=
      LinearMap.range_eq_top.mpr U.mkQ_surjective
    dsimp only [q]
    rw [pow_zero]
    change finrank k (LinearMap.range U.mkQ) = _
    rw [hr]
    simp
  have hqM : q M = 0 := by
    simp [q, hL]
  have hd0 : d 0 = finrank k (LinearMap.range f) := by
    dsimp only [d]
    rw [pow_zero] <;> rfl
  have htotal := total M le_rfl
  rw [hq0, hqM, hd0, Nat.mul_zero, zero_add] at htotal
  exact le_trans (Nat.le_add_right _ _) htotal

end RankCriteria.NilDelta

end
