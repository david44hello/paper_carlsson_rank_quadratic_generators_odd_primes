-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpExample
public import RankCriteria.SharpModel
public import RankCriteria.SharpSymmetric

@[expose] public section
noncomputable section

namespace RankCriteria.SharpAttain

open Module

open SharpData

theorem sharp (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) (b : ℕ) (hb : 2 ≤ b) :
    let U := Fin ((b+1)/2) → k
    let W := Fin (b/2) → k
    let D := U × (U →ₗ[k] W)
    ∃ S A : Submodule k (D →ₗ[k] Dual k D),
      (∀ f ∈ S, ∀ x y, f x y = f y x) ∧ (∀ f ∈ A, ∀ x, f x x = 0) ∧
      A ≠ ⊥ ∧ pairs S A ∧ dimension A = (b+1)^2/4 ∧
      (∀ x, finrank k (values S x) ≤ b) ∧ ∃ x, finrank k (values S x) = b := by
  let m := (b+1)/2
  let n := b/2
  haveI : NeZero m := ⟨by unfold m; omega⟩
  haveI : NeZero n := ⟨by unfold n; omega⟩
  intro U W D
  haveI : Nontrivial U := inferInstanceAs (Nontrivial (Fin m → k))
  haveI : Nontrivial W := inferInstanceAs (Nontrivial (Fin n → k))
  obtain ⟨T,hs,hz⟩ := SharpSymmetric.tensor k m h2
  obtain ⟨B,A,hB,hA,hp,hinj,hmax,x,hx⟩ := SharpExample.example_maps (U := U) (W := W) T hs hz
  obtain ⟨S,C,hS,hC,hne,hpairs,hd,hr⟩ := SharpModel.dualize B A hB hA hp hinj
  have hdU : finrank k U = m := by simp [U,m]
  have hdW : finrank k W = n := by simp [W,n]
  have hsum : finrank k U + finrank k W = b := by
    rw [hdU,hdW]; unfold m n; omega
  refine ⟨S,C,hS,hC,hne,hpairs,hd.trans ?_,
    fun y => (hr y).le.trans ((hmax y).trans hsum.le),x,(hr x).trans (hx.trans hsum)⟩
  change finrank k (U × (U →ₗ[k] W)) = _
  rw [Module.finrank_prod,Module.finrank_linearMap,hdU,hdW]
  rcases (show b = 2*n ∨ b = 2*n+1 by unfold n; omega) with h|h
  · have hm : m = n := by unfold m; omega
    rw [h,hm]
    ring_nf
    omega
  · have hm : m = n+1 := by unfold m; omega
    rw [h,hm]
    ring_nf
    omega

end RankCriteria.SharpAttain

end
