-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SignedBlock

open Module

open Equiv
variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
variable {Z : Type*} [AddCommGroup Z] [Module k Z]

/-- If reordering one tuple inside blocks changes its image only by sign,
one may make the whole equivariant operation alternating on these blocks. -/
theorem alternate (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : ι → End k V) (G : ι → End k W)
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (H : Subgroup (Perm (Fin s))) (hcard : (Nat.card H : k) ≠ 0) (h2 : (2 : k) ≠ 0)
    (f : W →ₗ[k] Z) (x : Fin s → V) (hn : f (M x) ≠ 0)
    (hperm : ∀ σ : H, f (M (fun i => x (σ.val i))) = (Perm.sign σ.val : ℤ) • f (M x)) :
    ∃ N : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W,
      (∀ a v, G a (N v) = N (fun i => g a (v i))) ∧ f (N x) ≠ 0 ∧
      ∀ v : Fin s → V, ∀ i j, i ≠ j → swap i j ∈ H → v i = v j → N v = 0 := by
  classical
  letI := Fintype.ofFinite H
  let term (σ : H) := (Perm.sign σ.val : ℤ) • M.domDomCongr σ.val
  let N := ∑ σ, term σ
  have evalN (v : Fin s → V) : N v =
      ∑ σ : H, (Perm.sign σ.val : ℤ) • M (fun i => v (σ.val i)) := by
    simp only [N, term, sum_apply, smul_apply, MultilinearMap.domDomCongr_apply]
  refine ⟨N,?_,?_,?_⟩
  · intro a v
    simp only [evalN,map_sum,map_zsmul,he]
  · rw [evalN, map_sum]
    have hterm (σ : H) :
        f ((Perm.sign σ.val : ℤ) • M (fun i => x (σ.val i))) = f (M x) := by
      rw [map_zsmul, hperm, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [← Nat.cast_smul_eq_nsmul k]
    exact smul_ne_zero hcard hn
  · intro v i j hij hmem hv
    let τ : H := ⟨swap i j,hmem⟩
    have hs (m) : v (τ.val m) = v m := by
      change v (swap i j m) = _
      by_cases h : m = i
      · subst m; simp [hv]
      by_cases h' : m = j
      · subst m; simp [hv]
      rw [Equiv.swap_apply_of_ne_of_ne h h']
    let F := fun σ : H => (Perm.sign σ.val : ℤ) • M (fun i => v (σ.val i))
    have hneg (σ : H) : F (τ * σ) = - F σ := by
      dsimp only [F, Subgroup.coe_mul, Perm.mul_apply]
      simp only [hs, map_mul, show Perm.sign τ.val = -1 from Perm.sign_swap hij]
      simp
    have hswap : -N v = N v := by
      rw [evalN]
      change -(∑ σ, F σ) = ∑ σ, F σ
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_congr rfl (fun σ _ => (hneg σ).symm)).trans
        (Equiv.sum_comp (Equiv.mulLeft τ) F)
    have hdouble : (2 : k) • N v = 0 := by
      rw [two_smul]
      exact (congrArg (· + N v) hswap.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp hdouble).resolve_left h2

end RankCriteria.SignedBlock

end
