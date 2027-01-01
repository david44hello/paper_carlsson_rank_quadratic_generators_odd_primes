-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpData

@[expose] public section
noncomputable section

namespace RankCriteria.SharpModel

open Module

open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]
variable {G J : Type*} [AddCommGroup G] [Module k G] [FiniteDimensional k G]
    [AddCommGroup J] [Module k J] [FiniteDimensional k J]

private theorem dual_separates (v : G) (h : ∀ φ : Dual k G, φ v = 0) :
    v = 0 := by
  let b := Module.Free.chooseBasis k G
  apply b.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  exact h (b.coord i)

private def components (T : D →ₗ[k] D →ₗ[k] G) :
    Dual k G →ₗ[k] (D →ₗ[k] Dual k D) where
  toFun φ :=
    { toFun := fun x => φ.comp (T x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        change φ (T (x + y) z) = φ (T x z) + φ (T y z)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := by
        intro a x
        apply LinearMap.ext
        intro z
        change φ (T (a • x) z) = a • φ (T x z)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
  map_add' := by
    intro φ ψ
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl
  map_smul' := by
    intro a φ
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl

private theorem values_components (T : D →ₗ[k] D →ₗ[k] G) (x : D) :
    values (LinearMap.range (components T)) x =
      LinearMap.range (T x).dualMap := by
  apply le_antisymm
  · rintro f ⟨g, ⟨φ, rfl⟩, rfl⟩
    exact ⟨φ, rfl⟩
  · rintro f ⟨φ, rfl⟩
    exact ⟨components T φ, ⟨φ, rfl⟩, rfl⟩

private theorem radical_components_eq_bot (T : D →ₗ[k] D →ₗ[k] G)
    (hinj : Function.Injective T) :
    radical (LinearMap.range (components T)) = ⊥ := by
  apply bot_unique
  intro z hz
  rw [Submodule.mem_bot]
  apply hinj
  rw [map_zero]
  apply LinearMap.ext
  intro y
  change T z y = 0
  apply dual_separates (k := k)
  intro φ
  have he : components T φ z = 0 := hz (components T φ) ⟨φ, rfl⟩
  exact DFunLike.congr_fun he y

private theorem dual_finrank (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    finrank K (Dual K V) = finrank K V := by
  change finrank K (V →ₗ[K] K) = finrank K V
  simp [Module.finrank_linearMap]

private def evalDual (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    V →ₗ[K] Dual K (Dual K V) where
  toFun v :=
    { toFun := fun φ => φ v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro φ
    exact map_add φ v w
  map_smul' := by
    intro a v
    apply LinearMap.ext
    intro φ
    exact map_smul φ a v

private theorem range_dual_finrank_le (T : D →ₗ[k] G) :
    finrank k (LinearMap.range T.dualMap) ≤
      finrank k (LinearMap.range T) := by
  have h : LinearMap.range T.dualMap ≤
      LinearMap.range T.rangeRestrict.dualMap := by
    rintro f ⟨φ, rfl⟩
    exact ⟨φ.comp (LinearMap.range T).subtype, rfl⟩
  calc
    finrank k (LinearMap.range T.dualMap) ≤
        finrank k (LinearMap.range T.rangeRestrict.dualMap) :=
      Submodule.finrank_mono h
    _ ≤ finrank k (Dual k (LinearMap.range T)) :=
      LinearMap.finrank_range_le _
    _ = finrank k (LinearMap.range T) :=
      dual_finrank k (LinearMap.range T)

private theorem range_dual_finrank (T : D →ₗ[k] G) :
    finrank k (LinearMap.range T.dualMap) =
      finrank k (LinearMap.range T) := by
  apply le_antisymm (range_dual_finrank_le T)
  have he : Function.Injective (evalDual k G) := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply dual_separates (k := k)
    intro φ
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hvw φ
  let i : LinearMap.range T →ₗ[k] Dual k (Dual k G) :=
    (evalDual k G).comp (LinearMap.range T).subtype
  have hi : Function.Injective i := by
    intro v w hvw
    apply Subtype.ext
    exact he hvw
  have hs : LinearMap.range i ≤ LinearMap.range T.dualMap.dualMap := by
    rintro f ⟨v, rfl⟩
    obtain ⟨x, hx⟩ := v.property
    refine ⟨evalDual k D x, ?_⟩
    apply LinearMap.ext
    intro φ
    change φ (T x) = φ (v : G)
    rw [hx]
  calc
    finrank k (LinearMap.range T) = finrank k (LinearMap.range i) :=
      (LinearEquiv.ofInjective i hi).finrank_eq
    _ ≤ finrank k (LinearMap.range T.dualMap.dualMap) :=
      Submodule.finrank_mono hs
    _ ≤ finrank k (LinearMap.range T.dualMap) :=
      range_dual_finrank_le T.dualMap

theorem dualize [Nontrivial D] (B : D →ₗ[k] D →ₗ[k] G) (A : D →ₗ[k] D →ₗ[k] J)
    (hB : ∀ x y, B x y = B y x) (hA : ∀ x, A x x = 0)
    (hp : ∀ x y, B x y = 0 → A x y = 0) (hinj : Function.Injective A) :
    ∃ S C : Submodule k (D →ₗ[k] Dual k D),
      (∀ f ∈ S, ∀ x y, f x y = f y x) ∧ (∀ f ∈ C, ∀ x, f x x = 0) ∧
      C ≠ ⊥ ∧ pairs S C ∧ dimension C = finrank k D ∧
      ∀ x, finrank k (values S x) = finrank k (LinearMap.range (B x)) := by
  have hrad := radical_components_eq_bot A hinj
  refine ⟨LinearMap.range (components B), LinearMap.range (components A),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro f ⟨φ, rfl⟩ x y
    change φ (B x y) = φ (B y x)
    rw [hB x y]
  · rintro f ⟨φ, rfl⟩ x
    change φ (A x x) = 0
    rw [hA x, map_zero]
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : D)
    have hxrad : x ∈ radical (LinearMap.range (components A)) := by
      rw [h]
      intro f hf
      rw [Submodule.mem_bot] at hf
      subst f
      rfl
    rw [hrad, Submodule.mem_bot] at hxrad
    exact hx hxrad
  · intro x y hxy f hf
    obtain ⟨φ, rfl⟩ := hf
    have hb : B x y = 0 := by
      apply dual_separates (k := k)
      intro ψ
      exact hxy (components B ψ) ⟨ψ, rfl⟩
    change φ (A x y) = 0
    rw [hp x y hb, map_zero]
  · have hzero : finrank k (radical (LinearMap.range (components A))) = 0 := by
      rw [hrad]
      simp
    unfold dimension
    rw [hzero, Nat.sub_zero]
  · intro x
    rw [values_components]
    exact range_dual_finrank (B x)

end RankCriteria.SharpModel

end
