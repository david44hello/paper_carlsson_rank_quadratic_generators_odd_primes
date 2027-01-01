-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.NilPolynomial

open Module

variable {k A W : Type*} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]

open Polynomial

private theorem generalized_inverse (f : A →ₗ[k] W) :
    ∃ L : W →ₗ[k] A, ∀ a, f (L (f a)) = f a := by
  have hsur : Function.Surjective f.rangeRestrict := by
    rintro ⟨w, a, rfl⟩
    exact ⟨a, rfl⟩
  have hinj : Function.Injective (LinearMap.range f).subtype := by
    intro x y h
    exact Subtype.ext h
  obtain ⟨r, hr⟩ :=
    LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
      (LinearMap.range_eq_top.mpr hsur)
  obtain ⟨s, hs⟩ :=
    LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
      (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨r.comp s, ?_⟩
  intro a
  have hs' : s (f a) = f.rangeRestrict a := by
    first
    | exact LinearMap.congr_fun hs (f.rangeRestrict a)
    | exact hs (f.rangeRestrict a)
  have hr' : f.rangeRestrict (r (f.rangeRestrict a)) = f.rangeRestrict a := by
    first
    | exact LinearMap.congr_fun hr (f.rangeRestrict a)
    | exact hr (f.rangeRestrict a)
  rw [LinearMap.comp_apply, hs']
  exact congrArg Subtype.val hr'

private theorem eval_matrix_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k A) (M N : Matrix ι ι (Polynomial k)) (d : Polynomial k)
    (hmul : M * N = d • (1 : Matrix ι ι (Polynomial k)))
    (t : k) (u v : A →ₗ[k] A)
    (hu : (evalRingHom t).mapMatrix M = LinearMap.toMatrix b b u)
    (hv : (evalRingHom t).mapMatrix N = LinearMap.toMatrix b b v) :
    ∀ x, u (v x) = d.eval t • x := by
  have he : u.comp v = d.eval t • (LinearMap.id : A →ₗ[k] A) := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, map_smul, LinearMap.toMatrix_id,
      ← hu, ← hv, ← map_mul, hmul]
    ext i j
    change (d * (1 : Matrix ι ι (Polynomial k)) i j).eval t =
      d.eval t * (1 : Matrix ι ι k) i j
    rw [eval_mul]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  intro x
  exact LinearMap.congr_fun he x

private theorem polynomial_of_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k A) (M : Matrix ι ι (Polynomial k))
    (B : k → A →ₗ[k] A)
    (hM : ∀ t, (evalRingHom t).mapMatrix M = LinearMap.toMatrix b b (B t))
    (a : A) :
    ∃ P : Polynomial A, ∀ t : k, P.eval (algebraMap k A t) = B t a := by
  let q : ι → Polynomial A := fun j =>
    ∑ i, (M i j).map (algebraMap k A) * C (b i)
  refine ⟨∑ j, C (algebraMap k A (b.repr a j)) * q j, ?_⟩
  intro t
  have evalSum (p : ι → Polynomial A) :
      (∑ i, p i).eval (algebraMap k A t) =
        ∑ i, (p i).eval (algebraMap k A t) := by
    exact map_sum (evalRingHom (algebraMap k A t)) p Finset.univ
  have hcol (j : ι) : (q j).eval (algebraMap k A t) = B t (b j) := by
    unfold q
    rw [evalSum]
    refine Eq.trans ?_ (b.sum_repr (B t (b j)))
    refine Finset.sum_congr rfl ?_
    intro i _
    have he : (M i j).eval t = b.repr (B t (b j)) i := by
      have e := congrArg (fun m : Matrix ι ι k => m i j) (hM t)
      change (M i j).eval t = LinearMap.toMatrix b b (B t) i j at e
      rw [LinearMap.toMatrix_apply] at e
      exact e
    rw [eval_mul, eval_C, eval_map, eval₂_at_apply, he, Algebra.smul_def]
  rw [evalSum]
  refine Eq.trans ?_ (congrArg (B t) (b.sum_repr a))
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [eval_mul, eval_C, hcol, map_smul, Algebra.smul_def]

private theorem kernel_transport (f g : A →ₗ[k] W) (u v : A →ₗ[k] A)
    (d : k) (hd : d ≠ 0)
    (hr : finrank k (LinearMap.range f) ≤ finrank k (LinearMap.range g))
    (hker : (LinearMap.ker f).map u ≤ LinearMap.ker g)
    (huv : ∀ x, u (v x) = d • x)
    (hvu : ∀ x, v (u x) = d • x) :
    finrank k (LinearMap.range f) = finrank k (LinearMap.range g) ∧
      ∀ a, g a = 0 → f (v a) = 0 := by
  have hi : Function.Injective u := by
    intro x y hxy
    have e := congrArg v hxy
    rw [hvu, hvu] at e
    have e' := congrArg (fun z : A => d⁻¹ • z) e
    simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using e'
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hg := LinearMap.finrank_range_add_finrank_ker g
  have he : finrank k (LinearMap.ker f) =
      finrank k ((LinearMap.ker f).map u) :=
    ((LinearMap.ker f).equivMapOfInjective u hi).finrank_eq
  have heq : (LinearMap.ker f).map u = LinearMap.ker g := by
    apply Submodule.eq_of_le_of_finrank_le hker
    rw [← he]
    omega
  rw [heq] at he
  refine ⟨by omega, ?_⟩
  intro a ha
  have hmem : u (v a) ∈ (LinearMap.ker f).map u := by
    rw [heq, huv]
    exact (LinearMap.ker g).smul_mem d (LinearMap.mem_ker.mpr ha)
  obtain ⟨y, hy, ey⟩ := hmem
  have ey' : y = v a := hi ey
  rw [← ey']
  exact LinearMap.mem_ker.mp hy

/-- A polynomial family at a point of maximal rank has polynomial
sections through every vector of its kernel, up to a nonzero scalar. -/
theorem lift [Infinite k] (F : k → A →ₗ[k] W)
    (hpoly : ∀ a : A, ∀ l : Dual k W, ∃ P : Polynomial k, ∀ t, l (F t a) = P.eval t)
    (hm : ∀ t, finrank k (LinearMap.range (F t)) ≤ finrank k (LinearMap.range (F 0))) :
    ∃ s : Set k, s.Finite ∧
      (∀ t ∉ s, finrank k (LinearMap.range (F t)) = finrank k (LinearMap.range (F 0))) ∧
      ∀ a, F 0 a = 0 → ∃ P : Polynomial A, P.coeff 0 = a ∧
        ∀ t ∉ s, F t (P.eval (algebraMap k A t)) = 0 := by
  classical
  obtain ⟨L, hL⟩ := generalized_inverse (F 0)
  let G : k → A →ₗ[k] A := fun t =>
    LinearMap.id + L.comp (F t - F 0)
  have hG0 : G 0 = LinearMap.id := by
    simp [G]
  have hsub (t : k) : (LinearMap.ker (F t)).map (G t) ≤ LinearMap.ker (F 0) := by
    rintro _ ⟨x, hx, rfl⟩
    change F t x = 0 at hx
    change F 0 (G t x) = 0
    simp only [G, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, hx, zero_sub, map_neg, map_add, hL, add_neg_cancel]
  let ι := Fin (finrank k A)
  let b : Basis ι k A := Module.finBasis k A
  have hentry : ∀ i j : ι, ∃ p : Polynomial k, ∀ t : k,
      LinearMap.toMatrix b b (G t) i j = p.eval t := by
    intro i j
    obtain ⟨p, hp⟩ := hpoly (b j) ((b.coord i).comp L)
    refine ⟨C (b.coord i (b j)) + (p - C (p.eval 0)), ?_⟩
    intro t
    rw [eval_add, eval_C, eval_sub, eval_C, ← hp t, ← hp 0,
      LinearMap.toMatrix_apply]
    change b.coord i (G t (b j)) = _
    simp only [G, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, map_add, map_sub]
  choose p hp using hentry
  let M : Matrix ι ι (Polynomial k) := Matrix.of p
  have hM (t : k) :
      (evalRingHom t).mapMatrix M = LinearMap.toMatrix b b (G t) := by
    ext i j
    exact (hp i j t).symm
  have hD0 : M.det.eval 0 = 1 := by
    have e : M.det.eval 0 = ((evalRingHom (0 : k)).mapMatrix M).det :=
      (evalRingHom (0 : k)).map_det M
    rw [e, hM, hG0, LinearMap.toMatrix_id, Matrix.det_one]
  have hD : M.det ≠ 0 := by
    intro h
    simpa [h] using hD0
  let J : k → A →ₗ[k] A := fun t =>
    (LinearMap.toMatrix b b).symm ((evalRingHom t).mapMatrix M.adjugate)
  have hJ (t : k) :
      (evalRingHom t).mapMatrix M.adjugate = LinearMap.toMatrix b b (J t) := by
    exact ((LinearMap.toMatrix b b).apply_symm_apply _).symm
  have hGJ (t : k) : ∀ x, G t (J t x) = M.det.eval t • x :=
    eval_matrix_product b M M.adjugate M.det (Matrix.mul_adjugate M)
      t (G t) (J t) (hM t) (hJ t)
  have hJG (t : k) : ∀ x, J t (G t x) = M.det.eval t • x :=
    eval_matrix_product b M.adjugate M M.det (Matrix.adjugate_mul M)
      t (J t) (G t) (hJ t) (hM t)
  have hJ0 (x : A) : J 0 x = x := by
    simpa only [hG0, LinearMap.id_apply, hD0, one_smul] using hGJ 0 x
  let s : Finset k := M.det.roots.toFinset
  have hnz (t : k) (ht : t ∉ s) : M.det.eval t ≠ 0 := by
    intro h
    apply ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr h)
  have hgood (t : k) (ht : t ∉ s) :
      finrank k (LinearMap.range (F t)) = finrank k (LinearMap.range (F 0)) ∧
        ∀ a, F 0 a = 0 → F t (J t a) = 0 :=
    kernel_transport (F t) (F 0) (G t) (J t) (M.det.eval t) (hnz t ht)
      (hm t) (hsub t) (hGJ t) (hJG t)
  refine ⟨(s : Set k), s.finite_toSet, ?_, ?_⟩
  · intro t ht
    exact (hgood t ht).1
  · intro a ha
    obtain ⟨P, hP⟩ := polynomial_of_matrix b M.adjugate J hJ a
    refine ⟨P, ?_, ?_⟩
    · simpa only [map_zero, hJ0, coeff_zero_eq_eval_zero] using hP 0
    · intro t ht
      rw [hP]
      exact (hgood t ht).2 a ha

theorem power_family (f : A →ₗ[k] W) (x y a : A) (b : ℕ) (l : Dual k W) :
    ∃ P : Polynomial k, ∀ t : k, l (f ((x + t • y)^b * a)) = P.eval t := by
  induction b generalizing a with
  | zero =>
    refine ⟨C (l (f a)), ?_⟩
    intro t
    simp
  | succ b ih =>
    obtain ⟨P, hP⟩ := ih (x * a)
    obtain ⟨Q, hQ⟩ := ih (y * a)
    refine ⟨P + X * Q, ?_⟩
    intro t
    have he : (x + t • y) ^ (b + 1) * a =
        (x + t • y) ^ b * (x * a) + t • ((x + t • y) ^ b * (y * a)) := by
      rw [pow_succ, mul_assoc, add_mul, smul_mul_assoc, mul_add, mul_smul_comm]
    rw [he, map_add, map_add, map_smul, map_smul, hP, hQ, smul_eq_mul,
      eval_add, eval_mul, eval_X]

end RankCriteria.NilPolynomial

end
