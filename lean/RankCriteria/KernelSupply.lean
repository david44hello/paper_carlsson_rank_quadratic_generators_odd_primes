-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.KernelSupply

open Module

variable {k L Q C : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]

private lemma normalizedForm (x : L) (hx : x ≠ 0) :
    ∃ f : Dual k L, f x = 1 := by
  classical
  let b := Module.finBasis k L
  have h : ∃ i, b.coord i x ≠ 0 := by
    by_contra! hn
    apply hx
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    exact hn i
  obtain ⟨i, hi⟩ := h
  refine ⟨(b.coord i x)⁻¹ • b.coord i, ?_⟩
  change (b.coord i x)⁻¹ * b.coord i x = 1
  exact inv_mul_cancel₀ hi

private lemma formKerBound (f : Dual k L) :
    finrank k L ≤ finrank k (LinearMap.ker f) + 1 := by
  have hr : finrank k (LinearMap.range f) ≤ 1 := by
    simpa only [Module.finrank_self] using (LinearMap.range f).finrank_le
  have he := f.finrank_range_add_finrank_ker
  omega

private lemma dualFinrank :
    finrank k (Dual k L) = finrank k L := by
  classical
  exact (Module.finBasis k L).toDualEquiv.finrank_eq.symm

private lemma separatingBound (B : Submodule k (Dual k L))
    (hsep : ∀ x : L, x ≠ 0 → ∃ b : B, (b : Dual k L) x ≠ 0) :
    finrank k L ≤ finrank k B := by
  classical
  let T : L →ₗ[k] Dual k B := LinearMap.flip B.subtype
  have hi : Function.Injective T := by
    intro x y hxy
    by_contra hne
    obtain ⟨b, hb⟩ := hsep (x - y) (sub_ne_zero.mpr hne)
    apply hb
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hxy b
  calc
    finrank k L = finrank k (LinearMap.range T) :=
      (LinearEquiv.ofInjective T hi).finrank_eq
    _ ≤ finrank k (Dual k B) := Submodule.finrank_le _
    _ = finrank k B := dualFinrank (k := k) (L := B)

private lemma imageKerBound (H : Submodule k C) (φ : Dual k C)
    (S : Q →ₗ[k] C)
    (hzero : ∃ a : Q, a ≠ 0 ∧ S a = 0)
    (hmem : ∀ c : H, φ (c : C) = 0 → (c : C) ∈ LinearMap.range S) :
    finrank k H ≤ finrank k Q := by
  let F : Dual k H := φ.comp H.subtype
  let W : Submodule k H := LinearMap.ker F
  let i : W →ₗ[k] C := H.subtype.comp W.subtype
  have hi : Function.Injective i := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact hxy
  have hiS : LinearMap.range i ≤ LinearMap.range S := by
    rintro _ ⟨x, rfl⟩
    exact hmem x.val x.property
  have hW : finrank k W ≤ finrank k (LinearMap.range S) := by
    calc
      finrank k W = finrank k (LinearMap.range i) :=
        (LinearEquiv.ofInjective i hi).finrank_eq
      _ ≤ finrank k (LinearMap.range S) := Submodule.finrank_mono hiS
  obtain ⟨a, ha, ha0⟩ := hzero
  let z : LinearMap.ker S := ⟨a, ha0⟩
  have hz : z ≠ 0 := by
    intro he
    apply ha
    exact congrArg (fun x : LinearMap.ker S => (x : Q)) he
  have hk : 0 < finrank k (LinearMap.ker S) :=
    Module.finrank_pos_iff.mpr ⟨⟨z, 0, hz⟩⟩
  have hd : finrank k H ≤ finrank k W + 1 := formKerBound F
  have he := S.finrank_range_add_finrank_ker
  omega

theorem independent (Z : L →ₗ[k] Q →ₗ[k] C)
    (htr : ∀ f : Dual k L, ∃ P : C →ₗ[k] Q, ∀ v w : L, ∀ t : Q,
      Z w (P (Z v t)) - Z v (P (Z w t)) = f v • Z w t - f w • Z v t)
    (v : L) (hv : v ≠ 0) (t : Q) (ht : Z v t = 0) (hw : ∃ w : L, Z w t ≠ 0)
    (h : 1 < finrank k (LinearMap.ker (Z.flip t))) :
    finrank k L ≤ finrank k (LinearMap.ker (Z v)) + 1 := by
  classical
  let K : Submodule k L := LinearMap.ker (Z.flip t)
  let H : Submodule k C := LinearMap.range (Z.flip t)
  let A : Submodule k Q := LinearMap.ker (Z v)
  obtain ⟨w, hwt⟩ := hw
  let y : H := ⟨Z w t, ⟨w, rfl⟩⟩
  obtain ⟨φ, hφ⟩ := normalizedForm (k := k) (Z w t) hwt
  have hφy : φ (y : C) = 1 := hφ
  obtain ⟨g, hg⟩ := normalizedForm (k := k) v hv
  let G : Dual k K := g.comp K.subtype
  let U : Submodule k K := LinearMap.ker G
  let j : U →ₗ[k] L := K.subtype.comp U.subtype
  have hj (u : U) : Z (j u) t = 0 := u.val.property
  have hgj (u : U) : g (j u) = 0 := u.property
  have hjne (u : U) (hu : u ≠ 0) : j u ≠ 0 := by
    intro he
    apply hu
    apply Subtype.ext
    apply Subtype.ext
    exact he
  have hK : finrank k K ≤ finrank k U + 1 := formKerBound G
  change 1 < finrank k K at h
  have hU : 0 < finrank k U := by omega
  haveI : Nontrivial U := Module.finrank_pos_iff.mp hU
  have supply (u : U) (hu : u ≠ 0) :
      ∃ P : C →ₗ[k] Q,
        (∀ c : H, Z v (P (c : C)) = 0) ∧
        (∀ c : H, Z (j u) (P (c : C)) = -(c : C)) ∧
        (∀ c : H, φ (c : C) = 0 → ∀ z : U,
          φ (Z (j z) (P (c : C))) = 0) := by
    obtain ⟨ℓ, hℓ⟩ := normalizedForm (k := k) (j u) (hjne u hu)
    let f : Dual k L := ℓ - ℓ v • g
    have hfv : f v = 0 := by
      simp [f, hg]
    have hfu : f (j u) = 1 := by
      simp [f, hℓ, hgj]
    obtain ⟨P, hP⟩ := htr f
    have act (x : L) (hx : Z x t = 0) (c : H) :
        Z x (P (c : C)) = -(f x • (c : C)) := by
      obtain ⟨w', hw'⟩ := c.property
      change Z w' t = (c : C) at hw'
      simpa only [hx, hw', map_zero, sub_zero, smul_zero, zero_sub]
        using hP w' x t
    refine ⟨P, ?_, ?_, ?_⟩
    · intro c
      rw [act v ht c, hfv, zero_smul, neg_zero]
    · intro c
      rw [act (j u) (hj u) c, hfu, one_smul]
    · intro c hc z
      rw [act (j z) (hj z) c, map_neg, map_smul, hc, smul_zero, neg_zero]
  let R : A →ₗ[k] Dual k U :=
    { toFun := fun a => φ.comp ((Z.flip (a : Q)).comp j)
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro z
        change φ (Z (j z) ((a : Q) + (b : Q))) =
          φ (Z (j z) (a : Q)) + φ (Z (j z) (b : Q))
        rw [map_add, map_add]
      map_smul' := by
        intro r a
        apply LinearMap.ext
        intro z
        change φ (Z (j z) (r • (a : Q))) =
          r • φ (Z (j z) (a : Q))
        rw [map_smul, map_smul] }
  have hR : finrank k U ≤ finrank k (LinearMap.range R) := by
    apply separatingBound (LinearMap.range R)
    intro u hu
    obtain ⟨P, hPv, hPu, _⟩ := supply u hu
    let a : A := ⟨P (y : C), hPv y⟩
    refine ⟨⟨R a, ⟨a, rfl⟩⟩, ?_⟩
    change φ (Z (j u) (P (y : C))) ≠ 0
    rw [hPu y, map_neg, hφy]
    exact neg_ne_zero.mpr one_ne_zero
  let N : Submodule k A := LinearMap.ker R
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  obtain ⟨P, hPv, hPu, hPφ⟩ := supply u hu
  let S : N →ₗ[k] C := (Z (j u)).comp (A.subtype.comp N.subtype)
  have hN : finrank k H ≤ finrank k N := by
    apply imageKerBound H φ S
    · let a : A := ⟨t, ht⟩
      have ha : R a = 0 := by
        apply LinearMap.ext
        intro z
        change φ (Z (j z) t) = 0
        rw [hj z, map_zero]
      let b : N := ⟨a, ha⟩
      refine ⟨b, ?_, ?_⟩
      · intro he
        have ht0 : t = 0 :=
          congrArg (fun n : N => (n.val : Q)) he
        apply hwt
        rw [ht0, map_zero]
      · exact hj u
    · intro c hc
      let a : A := ⟨P (c : C), hPv c⟩
      have ha : R a = 0 := by
        apply LinearMap.ext
        intro z
        exact hPφ c hc z
      let b : N := ⟨a, ha⟩
      refine ⟨-b, ?_⟩
      rw [map_neg]
      change -(Z (j u) (P (c : C))) = (c : C)
      rw [hPu c, neg_neg]
  have hE : finrank k H + finrank k K = finrank k L :=
    (Z.flip t).finrank_range_add_finrank_ker
  have hA : finrank k (LinearMap.range R) + finrank k N = finrank k A :=
    R.finrank_range_add_finrank_ker
  change finrank k L ≤ finrank k A + 1
  omega

end RankCriteria.KernelSupply

end
