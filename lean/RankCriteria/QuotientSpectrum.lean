-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.QuotientSpectrum

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private theorem charmatrix_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι k) (i j : ι) :
    A.charmatrix i j =
      (if i = j then Polynomial.X else 0) - Polynomial.C (A i j) := by
  first
  | rfl
  | simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
    done
  | simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply]

private theorem charpoly_blocks {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) k) (A : Matrix ι ι k) (B : Matrix κ κ k)
    (h₁ : ∀ i j, M (Sum.inl i) (Sum.inl j) = A i j)
    (h₂ : ∀ i j, M (Sum.inr i) (Sum.inl j) = 0)
    (h₃ : ∀ i j, M (Sum.inr i) (Sum.inr j) = B i j) :
    M.charpoly = A.charpoly * B.charpoly := by
  let N : Matrix ι κ (Polynomial k) :=
    M.charmatrix.submatrix Sum.inl Sum.inr
  have hm : M.charmatrix = Matrix.fromBlocks A.charmatrix N 0 B.charmatrix := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change M.charmatrix (Sum.inl i) (Sum.inl j) = A.charmatrix i j
      simp [charmatrix_entry, h₁]
    · rfl
    · change M.charmatrix (Sum.inr i) (Sum.inl j) = 0
      simp [charmatrix_entry, h₂]
    · change M.charmatrix (Sum.inr i) (Sum.inr j) = B.charmatrix i j
      simp [charmatrix_entry, h₃]
  change M.charmatrix.det = A.charmatrix.det * B.charmatrix.det
  rw [hm, Matrix.det_fromBlocks_zero₂₁]

private theorem charpoly_invariant (f : End k T) (p : Submodule k T)
    (h : ∀ t ∈ p, f t ∈ p) :
    f.charpoly = (f.restrict h).charpoly *
      (p.mapQ p f (fun {t} ht => h t ht)).charpoly := by
  classical
  let b := Module.finBasis k p
  let c := Module.finBasis k (T ⧸ p)
  choose v hv using fun i => p.mkQ_surjective (c i)
  let s : (T ⧸ p) →ₗ[k] T := c.constr k v
  have hs : p.mkQ.comp s = LinearMap.id := by
    apply c.ext
    intro i
    simp [s, hv]
  have hs' (q : T ⧸ p) : p.mkQ (s q) = q :=
    DFunLike.congr_fun hs q
  have hp (t : T) (ht : t ∈ p) : p.mkQ t = 0 := by
    change t ∈ LinearMap.ker p.mkQ
    rwa [Submodule.ker_mkQ]
  let l : (p × (T ⧸ p)) →ₗ[k] T := p.subtype.coprod s
  have hl (u : p × (T ⧸ p)) : p.mkQ (l u) = u.2 := by
    change p.mkQ (u.1.val + s u.2) = u.2
    rw [map_add, hp _ u.1.property, hs', zero_add]
  have hbij : Function.Bijective l := by
    constructor
    · intro u w he
      have he₂ : u.2 = w.2 := by
        rw [← hl u, ← hl w, he]
      refine Prod.ext ?_ he₂
      apply Subtype.ext
      change u.1.val + s u.2 = w.1.val + s w.2 at he
      rw [he₂] at he
      exact add_right_cancel he
    · intro t
      have ht : t - s (p.mkQ t) ∈ p := by
        have hz : t - s (p.mkQ t) ∈ LinearMap.ker p.mkQ := by
          change p.mkQ (t - s (p.mkQ t)) = 0
          rw [map_sub, hs', sub_self]
        rwa [Submodule.ker_mkQ] at hz
      refine ⟨(⟨_, ht⟩, p.mkQ t), ?_⟩
      exact sub_add_cancel t (s (p.mkQ t))
  let e := LinearEquiv.ofBijective l hbij
  let d := (b.prod c).map e
  have he₁ (u : p) : e (u, 0) = u.val := by
    change u.val + s 0 = u.val
    rw [map_zero, add_zero]
  have he₂ (t : T) : (e.symm t).2 = p.mkQ t := by
    rw [← hl (e.symm t)]
    change p.mkQ (e (e.symm t)) = p.mkQ t
    rw [e.apply_symm_apply]
  have hd₁ (i : Fin (finrank k p)) : d (Sum.inl i) = (b i).val := by
    simp [d, he₁]
  have hd₂ (i : Fin (finrank k (T ⧸ p))) :
      p.mkQ (d (Sum.inr i)) = c i := by
    rw [← he₂]
    simp [d]
  have hdrep₁ (u : p) (i : Fin (finrank k p)) :
      d.repr u.val (Sum.inl i) = b.repr u i := by
    rw [← he₁ u]
    first
    | change b.repr (e.symm (e (u, 0))).1 i = b.repr u i
      rw [e.symm_apply_apply]
    | simp [d]
  have hdrep₂ (t : T) (i : Fin (finrank k (T ⧸ p))) :
      d.repr t (Sum.inr i) = c.repr (p.mkQ t) i := by
    first
    | change c.repr (e.symm t).2 i = c.repr (p.mkQ t) i
      rw [he₂]
    | simp [d, he₂]
  let g : End k (T ⧸ p) := p.mapQ p f (fun {t} ht => h t ht)
  have hg (t : T) : p.mkQ (f t) = g (p.mkQ t) := rfl
  have hm :
      (LinearMap.toMatrix d d f).charpoly =
        (LinearMap.toMatrix b b (f.restrict h)).charpoly *
        (LinearMap.toMatrix c c g).charpoly := by
    apply charpoly_blocks
    · intro i j
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hd₁]
      exact hdrep₁ ((f.restrict h) (b j)) i
    · intro i j
      rw [LinearMap.toMatrix_apply, hdrep₂, hd₁,
        hp _ (h _ (b j).property), map_zero] <;> rfl
    · intro i j
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hdrep₂, hg, hd₂]
  simpa only [LinearMap.charpoly_toMatrix] using hm

private theorem charpoly_comp_of_finrank_eq
    {U V : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : U →ₗ[k] V) (g : V →ₗ[k] U)
    (h : finrank k U = finrank k V) :
    (f.comp g).charpoly = (g.comp f).charpoly := by
  let b := Module.finBasis k U
  let c := (Module.finBasis k V).reindex (finCongr h.symm)
  have hm :
      (LinearMap.toMatrix b c f * LinearMap.toMatrix c b g).charpoly =
      (LinearMap.toMatrix c b g * LinearMap.toMatrix b c f).charpoly := by
    first
    | apply Matrix.charpoly_mul_comm' <;> rfl
    | apply Matrix.charpoly_mul_comm <;> rfl
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp] at hm
  simpa only [LinearMap.charpoly_toMatrix] using hm

/-- Simultaneous factorization on the image and the quotient.
The dual identity has the same polynomial on the zero-product factors. -/
theorem factor (x z K Y : End k T) (hxz : x * z = 0) (hzx : z * x = 0) :
    (x * K + Y * z).charpoly = (inside x K).charpoly *
      ((toQuotient x Y).comp (fromQuotient x z hxz hzx)).charpoly ∧
    ((toQuotient x Y).comp (fromQuotient x z hxz hzx)).charpoly =
      ((fromQuotient x z hxz hzx).comp (toQuotient x Y)).charpoly := by
  constructor
  · have heq : ∀ t ∈ LinearMap.range x, (x * K + Y * z) t = (x * K) t := by
      rintro _ ⟨t, rfl⟩
      have hz : z (x t) = 0 := DFunLike.congr_fun hzx t
      change x (K (x t)) + Y (z (x t)) = x (K (x t))
      rw [hz, map_zero, add_zero]
    have hinv : ∀ t ∈ LinearMap.range x, (x * K + Y * z) t ∈ LinearMap.range x := by
      intro t ht
      rw [heq t ht]
      exact ⟨K t, rfl⟩
    have hres : (x * K + Y * z).restrict hinv = inside x K := by
      apply LinearMap.ext
      intro t
      exact Subtype.ext (heq t.val t.property)
    have hquot :
        (LinearMap.range x).mapQ (LinearMap.range x) (x * K + Y * z)
          (fun {t} ht => hinv t ht) =
        (toQuotient x Y).comp (fromQuotient x z hxz hzx) := by
      apply LinearMap.ext
      intro q
      obtain ⟨t, rfl⟩ := (LinearMap.range x).mkQ_surjective q
      change (LinearMap.range x).mkQ (x (K t) + Y (z t)) =
        (LinearMap.range x).mkQ (Y (z t))
      have hzero : (LinearMap.range x).mkQ (x (K t)) = 0 := by
        change x (K t) ∈ LinearMap.ker (LinearMap.range x).mkQ
        rw [Submodule.ker_mkQ]
        exact ⟨K t, rfl⟩
      rw [map_add, hzero, zero_add]
    rw [charpoly_invariant (x * K + Y * z) (LinearMap.range x) hinv,
      hres, hquot]
  · apply charpoly_comp_of_finrank_eq
    have hr := LinearMap.finrank_range_add_finrank_ker x
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range x)
    omega

theorem total (x z K Y : End k T) (hxz : x * z = 0) (hzx : z * x = 0)
    (a : k) :
    (x * K + Y * z).charpoly.rootMultiplicity a =
    (inside x K).charpoly.rootMultiplicity a +
    ((toQuotient x Y).comp (fromQuotient x z hxz hzx)).charpoly.rootMultiplicity a := by
  rw [(factor x z K Y hxz hzx).1]
  apply Polynomial.rootMultiplicity_mul
  all_goals
    first
    | exact mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
        (LinearMap.charpoly_monic _).ne_zero
    | exact (LinearMap.charpoly_monic _).ne_zero

end RankCriteria.QuotientSpectrum

end
