-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SharpKernel

open Module

variable {k V Y : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

private theorem finrank_killing_submodule (R W : Submodule k V)
    (H : Submodule k (R →ₗ[k] V)) (Q : Submodule k R)
    (hQ : ∀ f ∈ H, Q ≤ LinearMap.ker f)
    (hW : ∀ f ∈ H, ∀ u : R, f u ∈ W) :
    finrank k H ≤ finrank k (R ⧸ Q) * finrank k W := by
  let g (f : H) : (R ⧸ Q) →ₗ[k] W :=
    Q.liftQ (f.val.codRestrict W (hW f.val f.property)) (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact LinearMap.mem_ker.mp (hQ f.val f.property hx))
  let G : H →ₗ[k] ((R ⧸ Q) →ₗ[k] W) :=
    { toFun := g
      map_add' := by
        intro f f'
        apply LinearMap.ext
        intro z
        obtain ⟨x, rfl⟩ := Q.mkQ_surjective z
        rfl
      map_smul' := by
        intro c f
        apply LinearMap.ext
        intro z
        obtain ⟨x, rfl⟩ := Q.mkQ_surjective z
        rfl }
  have hi : Function.Injective G := by
    intro f f' he
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have he' := congrArg (fun l : (R ⧸ Q) →ₗ[k] W => (l (Q.mkQ x)).val) he
    exact he'
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_linearMap] at hb
  exact hb

private theorem finrank_comap_bound (R F W : Submodule k V)
    (hr : R ≤ F) (hw : W ≤ F) :
    finrank k R + finrank k W ≤
      finrank k F + finrank k (W.comap R.subtype) := by
  let K := W.comap R.subtype
  let i : ↥(R ⊓ W) →ₗ[k] K :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  have hi : Function.Injective i := by
    intro x y he
    have he' := congrArg (fun z : K => z.val.val) he
    exact Subtype.ext he'
  have hinf := LinearMap.finrank_le_finrank_of_injective hi
  have hsup := Submodule.finrank_mono (show R ⊔ W ≤ F from sup_le hr hw)
  rw [← Submodule.finrank_sup_add_finrank_inf_eq R W]
  exact Nat.add_le_add hsup hinf

/-- Kernel of evaluation for the sharp support count. -/
theorem bound (R F W : Submodule k V) (hr : R ≤ F) (hw : W ≤ F)
    (r : R) (hne : r ≠ 0)
    (H : Submodule k (R →ₗ[k] V))
    (h₁ : ∀ f ∈ H, f r = 0)
    (h₂ : ∀ f ∈ H, ∀ u : R, f u ∈ W)
    (h₃ : ∀ f ∈ H, ∀ u : R, u.val ∈ W → f u = 0)
    (hd : r.val ∈ W → finrank k R + finrank k W ≤ finrank k F) :
    finrank k H + finrank k W ≤ finrank k W * (finrank k F - finrank k W) := by
  obtain ⟨K, hKW, hnot, hdim⟩ :
      ∃ K : Submodule k R, K ≤ W.comap R.subtype ∧ r ∉ K ∧
        finrank k R + finrank k W ≤ finrank k F + finrank k K := by
    by_cases h : r.val ∈ W
    · refine ⟨⊥, bot_le, ?_, (hd h).trans (Nat.le_add_right _ _)⟩
      simpa only [Submodule.mem_bot] using hne
    · exact ⟨W.comap R.subtype, le_rfl, fun hx => h hx,
        finrank_comap_bound R F W hr hw⟩
  let Q : Submodule k R := K ⊔ Submodule.span k {r}
  have hrQ : r ∈ Q := by
    have hle : Submodule.span k {r} ≤ Q := le_sup_right
    exact hle (Submodule.subset_span (by simp))
  have hlt : K < Q := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    apply hnot
    rw [he]
    exact hrQ
  have hQ : ∀ f ∈ H, Q ≤ LinearMap.ker f := by
    intro f hf
    refine sup_le ?_ ?_
    · intro u hu
      exact LinearMap.mem_ker.mpr (h₃ f hf u (hKW hu))
    · apply Submodule.span_le.mpr
      intro u hu
      have he : u = r := Set.mem_singleton_iff.mp hu
      subst u
      exact LinearMap.mem_ker.mpr (h₁ f hf)
  have hquot : finrank k (R ⧸ Q) + 1 ≤ finrank k F - finrank k W := by
    have hstrict := Submodule.finrank_lt_finrank_of_lt hlt
    have hsum := Q.finrank_quotient_add_finrank
    omega
  calc
    finrank k H + finrank k W
        ≤ finrank k (R ⧸ Q) * finrank k W + finrank k W :=
      Nat.add_le_add_right (finrank_killing_submodule R W H Q hQ h₂) _
    _ = finrank k W * (finrank k (R ⧸ Q) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (finrank k W) (finrank k (R ⧸ Q))]
    _ ≤ finrank k W * (finrank k F - finrank k W) :=
      Nat.mul_le_mul_left _ hquot

end RankCriteria.SharpKernel

end
