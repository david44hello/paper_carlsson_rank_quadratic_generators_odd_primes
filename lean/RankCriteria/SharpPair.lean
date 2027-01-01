-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpData

@[expose] public section
noncomputable section

namespace RankCriteria.SharpPair

open Module

open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]

private lemma separate {V : Type*} [AddCommGroup V] [Module k V]
    (W : Submodule k V) (v : V) (hv : v ∉ W) :
    ∃ φ : Dual k V, (∀ w ∈ W, φ w = 0) ∧ φ v = 1 := by
  have hz (w : V) : W.mkQ w = 0 ↔ w ∈ W := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hq : W.mkQ v ≠ 0 := fun h => hv ((hz v).mp h)
  let i : k →ₗ[k] V ⧸ W :=
    (LinearMap.id : k →ₗ[k] k).smulRight (W.mkQ v)
  have hi : Function.Injective i := by
    intro x y h
    change x • W.mkQ v = y • W.mkQ v at h
    have hxy : (x - y) • W.mkQ v = 0 := by
      rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hxy).resolve_right hq)
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨p.comp W.mkQ, ?_, ?_⟩
  · intro w hw
    change p (W.mkQ w) = 0
    rw [(hz w).mpr hw, map_zero]
  · have h := DFunLike.congr_fun hp (1 : k)
    change p ((1 : k) • W.mkQ v) = 1 at h
    rw [one_smul] at h
    exact h

private lemma realize (φ : Dual k (Dual k D)) :
    ∃ y : D, ∀ g : Dual k D, g y = φ g := by
  obtain ⟨y, hy⟩ := (Module.evalEquiv k D).surjective φ
  exact ⟨y, fun g => DFunLike.congr_fun hy g⟩

theorem inclusion (S A : Submodule k (D →ₗ[k] Dual k D)) :
    pairs S A ↔ ∀ u, values A u ≤ values S u := by
  constructor
  · intro h u f hf
    change ∃ B ∈ A, B u = f at hf
    obtain ⟨B, hB, rfl⟩ := hf
    by_contra hn
    obtain ⟨φ, hzero, hone⟩ := separate (values S u) (B u) hn
    obtain ⟨y, hy⟩ := realize φ
    have hS : ∀ C ∈ S, C u y = 0 := by
      intro C hC
      rw [hy]
      exact hzero (C u) ⟨C, hC, rfl⟩
    have hBy := h u y hS B hB
    rw [hy, hone] at hBy
    exact one_ne_zero hBy
  · intro h x y hS B hB
    have hb : B x ∈ values S x := by
      apply h x
      exact ⟨B, hB, rfl⟩
    change ∃ C ∈ S, C x = B x at hb
    obtain ⟨C, hC, heq⟩ := hb
    rw [← heq]
    exact hS C hC

private lemma liftAux {X Z : Type*}
    [AddCommMonoid X] [Module k X]
    [AddCommGroup Z] [Module k Z]
    (Y : Submodule k Z) (e : X →ₗ[k] Y)
    (he : Function.Surjective e) :
    ∃ t : Z →ₗ[k] X, ∀ y : Y, e (t y.val) = y := by
  classical
  let b := Module.Basis.ofVectorSpace k Y
  choose g hg using fun j => he (b j)
  let s : Y →ₗ[k] X := b.constr k g
  have hs : e.comp s = LinearMap.id := by
    apply b.ext
    intro j
    change e (b.constr k g (b j)) = b j
    rw [Basis.constr_basis]
    exact hg j
  obtain ⟨p, hp⟩ := Y.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Y.subtype_injective)
  refine ⟨s.comp p, ?_⟩
  intro y
  have hpy : p y.val = y := DFunLike.congr_fun hp y
  change e (s (p y.val)) = y
  rw [hpy]
  exact DFunLike.congr_fun hs y

theorem lift (S : Submodule k (D →ₗ[k] Dual k D)) (u : D) :
    ∃ F : Dual k D →ₗ[k] D →ₗ[k] Dual k D, (∀ f, F f ∈ S) ∧
      ∀ f ∈ values S u, F f u = f := by
  classical
  let e : S →ₗ[k] values S u :=
    { toFun := fun B => ⟨B.val u, ⟨B.val, B.property, rfl⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Surjective e := by
    rintro ⟨f, hf⟩
    change ∃ B ∈ S, B u = f at hf
    obtain ⟨B, hB, h⟩ := hf
    exact ⟨⟨B, hB⟩, Subtype.ext h⟩
  obtain ⟨t, ht⟩ := liftAux (values S u) e he
  refine ⟨S.subtype.comp t, fun f => (t f).property, ?_⟩
  intro f hf
  have h := ht ⟨f, hf⟩
  exact congrArg (fun z : values S u => z.val) h

end RankCriteria.SharpPair

end
