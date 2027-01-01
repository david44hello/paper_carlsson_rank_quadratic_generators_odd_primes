-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.DetDerivative
public import RankCriteria.DerivativeClosure
public import RankCriteria.MinorTop
public import RankCriteria.RowMinors
public import RankCriteria.MinorEntry
public import RankCriteria.RankMinor
public import RankCriteria.HomogeneousWords

@[expose] public section
noncomputable section

namespace RankCriteria.MinorSpan

open Module

open MvPolynomial Matrix
variable {k ι m n : Type*} [Field k] [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [DecidableEq ι]
open MinorEntry

private theorem member (Z : ι → Matrix m n k) (r : ℕ) (a : Fin r → m) (b : Fin r → n) :
    ((polynomial Z).submatrix a b).det ∈ minors Z r :=
  Submodule.subset_span ⟨a,b,rfl⟩

private theorem stable (Z : ι → Matrix m n k)
    (h : ∀ i : ι, ∃ P : Matrix n m k, ∀ j l : ι, Z j * P * Z l - Z l * P * Z j =
      (if l = i then Z j else 0) - (if j = i then Z l else 0))
    (r : ℕ) (u : ι → k) (i : ι) :
    let D := mkDerivation k (fun j => C (σ := ι) (u j))
    ∀ F ∈ minors Z r, X i * D F ∈ minors Z r := by
  intro D F hF
  obtain ⟨P,hP⟩ := h i
  have hd := (MinorEntry.identity Z i P hP u).2
  induction hF using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,b,rfl⟩ := hf
    let A := polynomial Z
    let M := pencil Z u
    let B := Matrix.of fun j l : Fin r => ∑ x, C ((M*P) (a j) x) * A x (b l)
    let E := Matrix.of fun j l : Fin r =>
      ∑ y, C ((u i • (1 : Matrix n n k) - P*M) y (b l)) * A (a j) y
    have eq := DetDerivative.rows ((X i : MvPolynomial ι k) • D) (A.submatrix a b) B E
      (fun j l => by rw [Derivation.smul_apply,smul_eq_mul]; exact hd (a j) (b l))
    rw [Derivation.smul_apply,smul_eq_mul] at eq
    change X i * D (A.submatrix a b).det ∈ _
    rw [eq]
    apply Submodule.add_mem
    · refine Submodule.sum_mem _ fun j _ => ?_
      exact RowMinors.update A (minors Z r) (member Z r) a b j (fun x => (M*P) (a j) x)
    · have hm (c : Fin r → n) (d : Fin r → m) : (A.transpose.submatrix c d).det ∈ minors Z r := by
        change (A.submatrix d c).transpose.det ∈ _
        rw [Matrix.det_transpose]
        exact member Z r d c
      exact Submodule.sum_mem _ fun j _ =>
        RowMinors.update A.transpose (minors Z r) hm b a j
          (fun y => (u i • (1 : Matrix n n k) - P*M) y (b j))
  | zero => simp
  | add f g _ _ hf hg =>
    rw [map_add,mul_add]
    exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    change X i * D.toLinearMap (c • f) ∈ _
    rw [map_smul,mul_smul_comm]
    exact Submodule.smul_mem _ _ hf

private theorem evaluations (Z : ι → Matrix m n k) (v : ι → k)
    (r : ℕ) (a : Fin r → m) (b : Fin r → n) :
    MvPolynomial.eval v ((polynomial Z).submatrix a b).det = ((pencil Z v).submatrix a b).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext x y
  change MvPolynomial.eval v (∑ i, X i * C (Z i (a x) (b y))) =
    (∑ i, v i • Z i) (a x) (b y)
  simp [Matrix.sum_apply]

set_option maxHeartbeats 800000 in
theorem span (p : ℕ) [Fact p.Prime] [CharP k p] (Z : ι → Matrix m n k)
    (h : ∀ i : ι, ∃ P : Matrix n m k, ∀ j l : ι, Z j * P * Z l - Z l * P * Z j =
      (if l = i then Z j else 0) - (if j = i then Z l else 0))
    (r : ℕ) (hr : 0 < r) (hlt : r < p)
    (hu : ∃ u, r ≤ (pencil Z u).rank) :
    homogeneousSubmodule ι k r ≤ minors Z r ∧
      ∀ v : ι → k, v ≠ 0 → r ≤ (pencil Z v).rank := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨a,b,hmin⟩ := (RankMinor.rank _ _).mp hu
  have hspan : homogeneousSubmodule ι k r ≤ minors Z r := by
    refine HomogeneousWords.span _ _ ?_
    intro l hl
    have hi : Nonempty ι := by
      cases l with
      | nil => simp at hl; omega
      | cons i _ => exact ⟨i⟩
    obtain ⟨i⟩ := hi
    obtain ⟨P,hP⟩ := h i
    let D := mkDerivation k (fun j => C (σ := ι) (u j))
    let F := ((polynomial Z).submatrix a b).det
    let M := (pencil Z u).submatrix a b
    have he : (D.toLinearMap ^ r) F = C ((r.factorial : k)*M.det) :=
      MinorTop.leading _ _ _ (fun x y => (MinorEntry.identity Z i P hP u).1 _ _)
    have hw := DerivativeClosure.iterate D u (mkDerivation_X k _) (minors Z r)
      (stable Z h r u) F (member Z r a b) l
    have hc : (r.factorial : k)*M.det ≠ 0 := by
      refine mul_ne_zero ?_ hmin
      rw [Ne,CharP.cast_eq_zero_iff]
      exact fun he => hlt.not_ge ((Fact.out : p.Prime).dvd_factorial.mp he)
    rw [hl,he,mul_comm,MvPolynomial.C_mul'] at hw
    have hh := Submodule.smul_mem _ ((r.factorial : k)*M.det)⁻¹ hw
    rwa [inv_smul_smul₀ hc] at hh
  refine ⟨hspan,?_⟩
  intro v hv
  by_contra hbad
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hall
    exact hv (funext hall)
  have hz : ∀ F ∈ minors Z r, MvPolynomial.eval v F = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a,b,rfl⟩ := hf
      rw [evaluations]
      exact not_ne_iff.mp (fun hn => hbad ((RankMinor.rank _ _).mpr ⟨a,b,hn⟩))
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | smul c x _ hx => rw [Algebra.smul_def,map_mul,hx,mul_zero]
  have hx : X i ^ r ∈ homogeneousSubmodule ι k r := by
    exact isHomogeneous_X_pow _ _
  have hv' := hz _ (hspan hx)
  rw [map_pow,eval_X] at hv'
  exact pow_ne_zero r hi hv'

end RankCriteria.MinorSpan

end
