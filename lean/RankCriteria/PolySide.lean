-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LayerDimensions
public import RankCriteria.Planes

@[expose] public section
noncomputable section

namespace RankCriteria.PolySide

open Module

open Planes LayerDimensions
variable {k R T : Type*} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]

private lemma rank_bound {E : Type*} [AddCommGroup E] [Module k E]
    (U D : Submodule k T) (g : T →ₗ[k] E)
    (hDU : D ≤ U) (hD : D ≤ LinearMap.ker g) :
    finrank k ↥(U.map g) ≤ finrank k U - finrank k D := by
  let f : U →ₗ[k] E := g.comp U.subtype
  have he : U.map g = LinearMap.range f := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  have hker : finrank k D ≤ finrank k (LinearMap.ker f) := by
    let d : D →ₗ[k] LinearMap.ker f :=
      (Submodule.inclusion hDU).codRestrict (LinearMap.ker f)
        (fun v => hD v.property)
    have hd : Function.Injective d := by
      intro a b hab
      exact Subtype.ext
        (congrArg (fun z : LinearMap.ker f => z.val.val) hab)
    exact LinearMap.finrank_le_finrank_of_injective (f := d) hd
  rw [he]
  have hr := f.finrank_range_add_finrank_ker
  omega

private def rightAction (I : Ideal R) (j : ℕ) (u : R) :
    T →ₗ[k] ↥(I ^ j) →ₗ[k] T where
  toFun v :=
    { toFun := fun b => (u * b.val) • v
      map_add' := by
        intro b c
        change (u * (b.val + c.val)) • v =
          (u * b.val) • v + (u * c.val) • v
        rw [mul_add, add_smul]
      map_smul' := by
        intro c b
        change (u * (c • b.val)) • v = c • ((u * b.val) • v)
        rw [mul_smul_comm, smul_assoc] }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro b
    exact smul_add (u * b.val) v w
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro b
    exact smul_comm (u * b.val) c v

private lemma radical_step (I : Ideal R) (W : Submodule R T) (n : ℕ) :
    I ^ (n + 1) • W ≤ I ^ n • W := by
  rw [pow_succ', mul_smul]
  refine Submodule.smul_le.mpr ?_
  intro a _ v hv
  exact Submodule.smul_mem _ a hv

private lemma power_product_mem (I : Ideal R) (x : I) (p q : ℕ)
    (a : ↥(I ^ q)) :
    x.val ^ p * a.val ∈ I ^ (p + q) := by
  have hx : x.val ^ p ∈ I ^ p := by
    induction p with
    | zero => simp [Ideal.one_eq_top]
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_mem_mul ih x.property
  rw [pow_add]
  exact Ideal.mul_mem_mul hx a.property

private lemma kill_power_product (I : Ideal R) (W : Submodule R T)
    (p q : ℕ) (hz : I ^ (p + q) = ⊥)
    {a : R} (ha : a ∈ I ^ p) {v : T} (hv : v ∈ I ^ q • W) :
    a • v = 0 := by
  have h := Submodule.smul_mem_smul ha hv
  rw [← mul_smul, ← pow_add, hz] at h
  simpa using h

theorem upper (I : Ideal R) (i j m s : ℕ) (hs : s ≤ m)
    (hz : I^(i+j+m+1) = ⊥) (x : I)
    (F : ↥(I^i) →ₗ[k] ↥(I^j) →ₗ[k] End k T)
    (hF : ∀ a b t, F a b t = (x.val^m * (a.val * b.val)) • t) :
    width (side F) ≤ widths k I (⊤ : Submodule R T) (s+i) := by
  let W : Submodule R T := ⊤
  let U := radical k I W (s + i)
  let D := radical k I W (s + i + 1)
  let g : T →ₗ[k] ↥(I ^ j) →ₗ[k] T :=
    rightAction I j (x.val ^ (m - s))
  have hDU : D ≤ U := by
    intro v hv
    exact radical_step I W (s + i) hv
  have hplane : plane (side F) ≤ U.map g := by
    unfold plane
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, t, rfl⟩
    refine ⟨(x.val ^ s * a.val) • t, ?_, ?_⟩
    · change (x.val ^ s * a.val) • t ∈ I ^ (s + i) • W
      exact Submodule.smul_mem_smul (power_product_mem I x s i a)
        (show t ∈ W from Submodule.mem_top)
    · apply LinearMap.ext
      intro b
      change (x.val ^ (m - s) * b.val) • ((x.val ^ s * a.val) • t) =
        F a b t
      rw [hF a b t, ← mul_smul]
      have hp : x.val ^ (m - s) * x.val ^ s = x.val ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hs]
      rw [← hp]
      apply congrArg (fun r : R => r • t)
      ac_rfl
  have hker : D ≤ LinearMap.ker g := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro b
    change (x.val ^ (m - s) * b.val) • v = 0
    have hz' : I ^ ((m - s + j) + (s + i + 1)) = ⊥ := by
      rw [show (m - s + j) + (s + i + 1) = i + j + m + 1 by omega]
      exact hz
    exact kill_power_product I W (m - s + j) (s + i + 1) hz'
      (power_product_mem I x (m - s) j b) hv
  exact (Submodule.finrank_mono hplane).trans (rank_bound U D g hDU hker)

end RankCriteria.PolySide

end
