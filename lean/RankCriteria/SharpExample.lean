-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SharpExample

open Module

variable {k U W : Type*} [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
variable {G : Type*} [AddCommGroup G] [Module k G] [FiniteDimensional k G]
    [Nontrivial U] [Nontrivial W]

private lemma exists_map_apply_eq {u : U} (hu : u ≠ 0) (w : W) :
    ∃ b : U →ₗ[k] W, b u = w := by
  let e := Module.Basis.ofVectorSpace k U
  obtain ⟨i, hi⟩ : ∃ i, e.repr u i ≠ 0 := by
    by_contra! h
    apply hu
    apply e.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    exact h i
  let f : U →ₗ[k] k := e.coord i
  have hf : f u ≠ 0 := hi
  refine ⟨f.smulRight ((f u)⁻¹ • w), ?_⟩
  change f u • ((f u)⁻¹ • w) = w
  rw [smul_smul, mul_inv_cancel₀ hf, one_smul]

theorem example_maps (S : U →ₗ[k] U →ₗ[k] G)
    (hs : ∀ u v, S u v = S v u) (hz : ∀ u v, S u v = 0 → u = 0 ∨ v = 0) :
    let D := U × (U →ₗ[k] W)
    ∃ (B : D →ₗ[k] D →ₗ[k] (G × W)) (A : D →ₗ[k] D →ₗ[k] W),
      (∀ x y, B x y = B y x) ∧ (∀ x, A x x = 0) ∧
      (∀ x y, B x y = 0 → A x y = 0) ∧ Function.Injective A ∧
      (∀ x, finrank k (LinearMap.range (B x)) ≤ finrank k U + finrank k W) ∧
      ∃ x, finrank k (LinearMap.range (B x)) = finrank k U + finrank k W := by
  dsimp only
  let B : (U × (U →ₗ[k] W)) →ₗ[k] (U × (U →ₗ[k] W)) →ₗ[k] (G × W) :=
    LinearMap.mk₂ k
      (fun x y : U × (U →ₗ[k] W) => (S x.1 y.1, x.2 y.1 + y.2 x.1))
      (by
        intros
        apply Prod.ext <;> simp <;> abel)
      (by
        intros
        apply Prod.ext <;> simp [smul_add])
      (by
        intros
        apply Prod.ext <;> simp <;> abel)
      (by
        intros
        apply Prod.ext <;> simp [smul_add])
  let A : (U × (U →ₗ[k] W)) →ₗ[k] (U × (U →ₗ[k] W)) →ₗ[k] W :=
    LinearMap.mk₂ k
      (fun x y : U × (U →ₗ[k] W) => x.2 y.1 - y.2 x.1)
      (by
        intros
        simp <;> abel)
      (by
        intros
        simp [smul_sub])
      (by
        intros
        simp <;> abel)
      (by
        intros
        simp [smul_sub])
  let F : U → (U × W →ₗ[k] G × W) :=
    fun u => (S u).prodMap (LinearMap.id : W →ₗ[k] W)
  have hsub (x : U × (U →ₗ[k] W)) :
      LinearMap.range (B x) ≤ LinearMap.range (F x.1) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(y.1, x.2 y.1 + y.2 x.1), rfl⟩
  refine ⟨B, A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    change (S x.1 y.1, x.2 y.1 + y.2 x.1) =
      (S y.1 x.1, y.2 x.1 + x.2 y.1)
    rw [hs x.1 y.1, add_comm]
  · intro x
    change x.2 x.1 - x.2 x.1 = 0
    exact sub_self _
  · intro x y h
    have hS : S x.1 y.1 = 0 := congrArg Prod.fst h
    have hW : x.2 y.1 + y.2 x.1 = 0 := congrArg Prod.snd h
    change x.2 y.1 - y.2 x.1 = 0
    rcases hz x.1 y.1 hS with hx | hy
    · simpa [hx] using hW
    · simp [hy] at hW
      simp [hy, hW]
  · intro x y h
    have h₂ : x.2 = y.2 := by
      apply LinearMap.ext
      intro v
      have he := congrArg (fun f : (U × (U →ₗ[k] W)) →ₗ[k] W => f (v, 0)) h
      change x.2 v - (0 : U →ₗ[k] W) x.1 =
        y.2 v - (0 : U →ₗ[k] W) y.1 at he
      simpa using he
    have heval (b : U →ₗ[k] W) : b x.1 = b y.1 := by
      have he := congrArg (fun f : (U × (U →ₗ[k] W)) →ₗ[k] W => f (0, b)) h
      change x.2 0 - b x.1 = y.2 0 - b y.1 at he
      simpa using he
    refine Prod.ext ?_ h₂
    by_contra hne
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨b, hb⟩ :=
      exists_map_apply_eq (k := k) (sub_ne_zero.mpr hne) w
    apply hw
    rw [← hb, map_sub, heval b, sub_self]
  · intro x
    calc
      finrank k (LinearMap.range (B x))
          ≤ finrank k (LinearMap.range (F x.1)) :=
            Submodule.finrank_mono (hsub x)
      _ ≤ finrank k (U × W) := LinearMap.finrank_range_le (F x.1)
      _ = finrank k U + finrank k W := by rw [Module.finrank_prod]
  · obtain ⟨u, hu⟩ := exists_ne (0 : U)
    refine ⟨(u, 0), ?_⟩
    have hr : LinearMap.range (B (u, 0)) = LinearMap.range (F u) := by
      apply le_antisymm (hsub (u, 0))
      rintro _ ⟨⟨v, w⟩, rfl⟩
      obtain ⟨b, hb⟩ := exists_map_apply_eq (k := k) hu w
      refine ⟨(v, b), ?_⟩
      change (S u v, (0 : U →ₗ[k] W) v + b u) = (S u v, w)
      simp [hb]
    have hi : Function.Injective (F u) := by
      rintro ⟨v, w⟩ ⟨v', w'⟩ he
      change (S u v, w) = (S u v', w') at he
      have hv : S u v = S u v' := congrArg Prod.fst he
      have hw : w = w' := congrArg Prod.snd he
      have hv0 : S u (v - v') = 0 := by
        rw [map_sub, hv, sub_self]
      have hv' : v = v' :=
        sub_eq_zero.mp ((hz u (v - v') hv0).resolve_left hu)
      exact Prod.ext hv' hw
    rw [hr, ← (LinearEquiv.ofInjective (F u) hi).finrank_eq,
      Module.finrank_prod]

end RankCriteria.SharpExample

end
