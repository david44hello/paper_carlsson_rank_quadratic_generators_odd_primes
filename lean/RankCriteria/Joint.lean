-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section

noncomputable section

namespace RankCriteria.Joint

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

variable [FiniteDimensional k T]

private theorem exists_retraction {V : Type*} [AddCommGroup V] [Module k V]
    (S : Submodule k V) :
    ∃ q : V →ₗ[k] S, ∀ x : S, q x.val = x := by
  classical
  have hker : LinearMap.ker S.subtype = ⊥ :=
    LinearMap.ker_eq_bot.mpr S.subtype_injective
  obtain ⟨q, hq⟩ :=
    LinearMap.exists_leftInverse_of_injective S.subtype hker
  refine ⟨q, fun x => ?_⟩
  first
  | exact LinearMap.congr_fun hq x
  | exact congrArg (fun f : S →ₗ[k] S => f x) hq
  | exact hq x

private theorem dual_dimension (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    finrank K (Dual K V) = finrank K V := by
  classical
  rw [Module.finrank_eq_card_basis (Module.finBasis K V).dualBasis,
    Fintype.card_fin]

private theorem rank_nullity_aux (K U V : Type*) [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [FiniteDimensional K U] [FiniteDimensional K V] (f : U →ₗ[K] V) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) =
      finrank K U := by
  exact f.finrank_range_add_finrank_ker

theorem joint_finrank (F : Submodule k (Module.End k T)) (t : T) (φ : Dual k T) :
    finrank k (LinearMap.range (joint F t φ)) =
      finrank k (LinearMap.range (evalVec F t)) +
      finrank k (LinearMap.range
        ((evalDual F φ).domRestrict (LinearMap.ker (evalVec F t)))) := by
  let K := LinearMap.ker (evalVec F t)
  let d : K →ₗ[k] Dual k T := (evalDual F φ).domRestrict K
  have hj (x : F) :
      x ∈ LinearMap.ker (joint F t φ) ↔ x ∈ K ∧ evalDual F φ x = 0 := by
    change (evalVec F t x, evalDual F φ x) = (0, 0) ↔
      evalVec F t x = 0 ∧ evalDual F φ x = 0
    simp only [Prod.mk.injEq]
  let e : LinearMap.ker d ≃ₗ[k] LinearMap.ker (joint F t φ) :=
    { toFun := fun x =>
        ⟨x.val.val, (hj x.val.val).mpr ⟨x.val.property, x.property⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, ((hj x.val).mp x.property).1⟩,
          ((hj x.val).mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd := rank_nullity_aux k K (Dual k T) d
  rw [e.finrank_eq] at hd
  have hsum :
      finrank k (LinearMap.range (joint F t φ)) +
          finrank k (LinearMap.ker (joint F t φ)) =
        (finrank k (LinearMap.range (evalVec F t)) +
          finrank k (LinearMap.range d)) +
          finrank k (LinearMap.ker (joint F t φ)) := by
    rw [add_assoc, hd, rank_nullity_aux k F (T × Dual k T) (joint F t φ)]
    exact (rank_nullity_aux k F T (evalVec F t)).symm
  exact Nat.add_right_cancel hsum

theorem joint_finrank_le (A : Submodule k (Module.End k T))
    (hcomm : ∀ a b : A, Commute a.val b.val) (t : T) (φ : Dual k T) :
    finrank k (LinearMap.range (joint A t φ)) ≤ finrank k T := by
  let W := LinearMap.range (evalVec A t)
  let K := LinearMap.ker (evalVec A t)
  let d := (evalDual A φ).domRestrict K
  let R : Dual k T →ₗ[k] Dual k W :=
    { toFun := fun f => f.comp W.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨q, hq⟩ := exists_retraction W
  have hR : Function.Surjective R := by
    intro f
    refine ⟨f.comp q, ?_⟩
    apply LinearMap.ext
    intro x
    change f (q x.val) = f x
    rw [hq x]
  have hdim := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hR, finrank_top,
    dual_dimension k W, dual_dimension k T] at hdim
  have hle : LinearMap.range d ≤ LinearMap.ker R := by
    rintro _ ⟨a, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    rintro ⟨_, ⟨b, rfl⟩⟩
    change φ (a.val.val (b.val t)) = 0
    have hc : a.val.val (b.val t) = b.val (a.val.val t) :=
      congrArg (fun f : Module.End k T => f t) (hcomm a.val b).eq
    have ha : a.val.val t = 0 := a.property
    rw [hc, ha, map_zero, map_zero]
  rw [joint_finrank]
  exact le_trans (Nat.add_le_add le_rfl (Submodule.finrank_mono hle))
    (le_of_eq hdim)

private theorem exists_coordinates {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S : Submodule k V) :
    ∃ c : Fin (finrank k S) → Dual k V,
      (Matrix.of fun i j => c i ((Module.finBasis k S) j).val).det ≠ 0 := by
  classical
  obtain ⟨q, hq⟩ := exists_retraction S
  let n := finrank k S
  let B := Module.finBasis k S
  let c : Fin n → Dual k V := fun i => (B.coord i).comp q
  have hm :
      (Matrix.of fun i j => c i (B j).val) =
        (1 : Matrix (Fin n) (Fin n) k) := by
    apply Matrix.ext
    intro i j
    change B.repr (q (B j).val) i = (1 : Matrix (Fin n) (Fin n) k) i j
    rw [hq]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  refine ⟨c, ?_⟩
  change (Matrix.of fun i j => c i (B j).val).det ≠ 0
  rw [hm, Matrix.det_one]
  exact one_ne_zero

private theorem exists_detected_basis {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S : Submodule k V) :
    ∃ (B : Fin (finrank k S) → S) (c : Fin (finrank k S) → Dual k V),
      (Matrix.of fun i j => c i (B j).val).det ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_coordinates S
  exact ⟨fun i => (Module.finBasis k S) i, c, hc⟩

private theorem finrank_ge_of_det {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S : Submodule k V) {n : ℕ}
    (c : Fin n → Dual k V) (u : Fin n → V)
    (hu : ∀ i, u i ∈ S)
    (hdet : (Matrix.of fun i j => c i (u j)).det ≠ 0) :
    n ≤ finrank k S := by
  classical
  let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => c i (u j)
  let v : Fin n → S := fun i => ⟨u i, hu i⟩
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hv : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmg : M.mulVec g = 0 := by
      funext j
      have hs := congrArg ((c j).comp S.subtype) hg
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hs
      change ∑ i, g i * c j (u i) = 0 at hs
      change ∑ i, c j (u i) * g i = 0
      simpa only [mul_comm] using hs
    have hg0 : g = 0 := by
      calc
        g = (M⁻¹ * M).mulVec g := by
          rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
        _ = 0 := by
          rw [← Matrix.mulVec_mulVec, hmg, Matrix.mulVec_zero]
    subst g
    simp
  simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank

private theorem exists_nonzero_parameter [Infinite k]
    {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ}
    (c : Fin n → Dual k V) (u v : Fin n → V)
    (hdet : (Matrix.of fun i j => c i (u j)).det ≠ 0) :
    ∃ z : k, z ≠ 0 ∧
      (Matrix.of fun i j => c i (u j + z • v j)).det ≠ 0 := by
  classical
  let P : Matrix (Fin n) (Fin n) (Polynomial k) :=
    Matrix.of fun i j =>
      Polynomial.C (c i (u j)) + Polynomial.X * Polynomial.C (c i (v j))
  have hev (z : k) :
      Polynomial.eval z P.det =
        (Matrix.of fun i j => c i (u j + z • v j)).det := by
    change (Polynomial.evalRingHom z) P.det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    change Polynomial.eval z
      (Polynomial.C (c i (u j)) + Polynomial.X * Polynomial.C (c i (v j))) =
        c i (u j + z • v j)
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, map_add, map_smul, smul_eq_mul]
  have hP : P.det ≠ 0 := by
    intro h
    apply hdet
    have h0 := hev 0
    rw [h, Polynomial.eval_zero] at h0
    simpa only [zero_smul, add_zero] using h0.symm
  have hn : Polynomial.X * P.det ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero hP
  by_contra h
  apply hn
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_X, hev]
  by_cases hz : z = 0
  · rw [hz, zero_mul]
  · refine mul_eq_zero.mpr (Or.inr ?_)
    by_contra hne
    exact h ⟨z, hz, hne⟩

theorem range_le_of_maximal [Infinite k]
    (F : Submodule k (Module.End k T)) (t : T)
    (hmax : ∀ b : T, finrank k (LinearMap.range (evalVec F b)) ≤
      finrank k (LinearMap.range (evalVec F t)))
    (a : F) (ha : a ∈ LinearMap.ker (evalVec F t)) :
    LinearMap.range a.val ≤ LinearMap.range (evalVec F t) := by
  classical
  rintro _ ⟨b, rfl⟩
  let W := LinearMap.range (evalVec F t)
  let S := W ⊔ Submodule.span k ({a.val b} : Set T)
  let n := finrank k S
  let B := Module.finBasis k S
  have hat : a.val t = 0 := ha
  have hlift (i : Fin n) :
      ∃ (d : F) (r : k), d.val t + r • a.val b = (B i).val := by
    have hi : (B i).val ∈ W ⊔ Submodule.span k ({a.val b} : Set T) :=
      (B i).property
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hi
    obtain ⟨d, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨d, r, he⟩
  choose d r hdr using hlift
  obtain ⟨c, hc⟩ := exists_coordinates S
  obtain ⟨z, hz, hdet⟩ := exists_nonzero_parameter c
    (fun i => (B i).val) (fun i => (d i).val b) hc
  have hm (i : Fin n) :
      (B i).val + z • (d i).val b ∈ LinearMap.range (evalVec F (t + z • b)) := by
    refine ⟨d i + (r i / z) • a, ?_⟩
    change (d i).val (t + z • b) + (r i / z) • a.val (t + z • b) =
      (B i).val + z • (d i).val b
    rw [map_add, map_smul, map_add, map_smul, hat, zero_add,
      smul_smul, div_mul_cancel₀ _ hz, ← hdr i]
    exact add_right_comm _ _ _
  have hdim : finrank k S ≤ finrank k (LinearMap.range (evalVec F (t + z • b))) :=
    finrank_ge_of_det _ c (fun i => (B i).val + z • (d i).val b) hm hdet
  have hWS : W ≤ S := le_sup_left
  have he : W = S :=
    Submodule.eq_of_le_of_finrank_le hWS (hdim.trans (hmax (t + z • b)))
  have hb : a.val b ∈ S := by
    apply (show Submodule.span k ({a.val b} : Set T) ≤ S from le_sup_right)
    exact Submodule.subset_span (Set.mem_singleton _)
  change a.val b ∈ W
  rw [he]
  exact hb

private theorem exists_max_nat {α : Type*} [Nonempty α]
    (f : α → ℕ) (N : ℕ) (hN : ∀ a, f a ≤ N) :
    ∃ a, ∀ b, f b ≤ f a := by
  classical
  induction N with
  | zero =>
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨a, fun b => (hN b).trans (Nat.zero_le _)⟩
  | succ N ih =>
    by_cases h : ∃ a, f a = N.succ
    · obtain ⟨a, ha⟩ := h
      refine ⟨a, fun b => ?_⟩
      rw [ha]
      exact hN b
    · apply ih
      intro a
      exact Nat.le_of_lt_succ
        (lt_of_le_of_ne (hN a) (fun he => h ⟨a, he⟩))

private theorem maximal_rank_pos
    (F : Submodule k (Module.End k T)) (hF : F ≠ ⊥) (t : T)
    (hmax : ∀ b : T, finrank k (LinearMap.range (evalVec F b)) ≤
      finrank k (LinearMap.range (evalVec F t))) :
    0 < finrank k (LinearMap.range (evalVec F t)) := by
  by_contra hn
  apply hF
  refine eq_bot_iff.mpr ?_
  intro a ha
  change a = 0
  apply LinearMap.ext
  intro b
  change a b = 0
  by_contra hb
  let y : LinearMap.range (evalVec F b) :=
    ⟨a b, ⟨⟨a, ha⟩, rfl⟩⟩
  haveI : Nontrivial (LinearMap.range (evalVec F b)) :=
    ⟨⟨y, 0, fun h => hb (congrArg Subtype.val h)⟩⟩
  exact hn (lt_of_lt_of_le Module.finrank_pos (hmax b))

private theorem finrank_family_le {n : ℕ} (V : Fin n → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    (r : ℕ) (h : ∀ i, finrank k (V i) ≤ r) :
    finrank k ((i : Fin n) → V i) ≤ n * r := by
  classical
  let B (i : Fin n) := Module.finBasis k (V i)
  let c (i : Fin n) (j : Fin r) : Dual k (V i) :=
    if hj : j.val < finrank k (V i) then
      (B i).coord ⟨j.val, hj⟩
    else 0
  let u : ((i : Fin n) → V i) →ₗ[k] ((Fin n × Fin r) → k) :=
    { toFun := fun x p => c p.1 p.2 (x p.1)
      map_add' := fun x y =>
        funext fun p => (c p.1 p.2).map_add (x p.1) (y p.1)
      map_smul' := fun a x =>
        funext fun p => (c p.1 p.2).map_smul a (x p.1) }
  have hu : Function.Injective u := by
    intro x y hxy
    funext i
    apply (B i).repr.injective
    apply Finsupp.ext
    intro j
    let m : Fin r := ⟨j.val, lt_of_lt_of_le j.isLt (h i)⟩
    have hm : m.val < finrank k (V i) := j.isLt
    have he := congrFun hxy (i, m)
    change c i m (x i) = c i m (y i) at he
    simp only [c, dif_pos hm] at he
    exact he
  have hdim := LinearMap.finrank_le_finrank_of_injective hu
  simpa only [Module.finrank_pi, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin] using hdim

private theorem exists_large_dual_rank [Infinite k]
    (F : Submodule k (Module.End k T)) (t : T)
    (hmax : ∀ b : T, finrank k (LinearMap.range (evalVec F b)) ≤
      finrank k (LinearMap.range (evalVec F t))) :
    ∃ φ : Dual k T,
      finrank k F ≤ finrank k (LinearMap.range (evalVec F t)) +
        finrank k (LinearMap.range (evalVec F t)) *
          finrank k (LinearMap.range
            ((evalDual F φ).domRestrict (LinearMap.ker (evalVec F t)))) := by
  classical
  let W := LinearMap.range (evalVec F t)
  let K := LinearMap.ker (evalVec F t)
  let n := finrank k W
  let d (ψ : Dual k T) : K →ₗ[k] Dual k T :=
    (evalDual F ψ).domRestrict K
  obtain ⟨φ, hφ⟩ := exists_max_nat
    (fun ψ : Dual k T => finrank k (LinearMap.range (d ψ)))
    (finrank k (Dual k T)) (fun ψ => (LinearMap.range (d ψ)).finrank_le)
  obtain ⟨q, hq⟩ := exists_retraction W
  let B := Module.finBasis k W
  let f : Fin n → Dual k T := fun i => (B.coord i).comp q
  let L : K →ₗ[k] ((i : Fin n) → LinearMap.range (d (f i))) :=
    LinearMap.pi fun i => (d (f i)).rangeRestrict
  have hL : Function.Injective L := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    let y : W :=
      ⟨a.val.val x, range_le_of_maximal F t hmax a.val a.property ⟨x, rfl⟩⟩
    let z : W :=
      ⟨b.val.val x, range_le_of_maximal F t hmax b.val b.property ⟨x, rfl⟩⟩
    have hyz : y = z := by
      apply B.repr.injective
      apply Finsupp.ext
      intro i
      have he := congrArg
        (fun u : LinearMap.range (d (f i)) => u.val x) (congrFun hab i)
      change B.repr (q y.val) i = B.repr (q z.val) i at he
      rw [hq y, hq z] at he
      exact he
    exact congrArg Subtype.val hyz
  have hker : finrank k K ≤ n * finrank k (LinearMap.range (d φ)) := by
    calc
      finrank k K ≤
          finrank k ((i : Fin n) → LinearMap.range (d (f i))) :=
        LinearMap.finrank_le_finrank_of_injective hL
      _ ≤ n * finrank k (LinearMap.range (d φ)) :=
        finrank_family_le (k := k)
          (fun i : Fin n => ↥(LinearMap.range (d (f i))))
          (finrank k (LinearMap.range (d φ))) (fun i => hφ (f i))
  refine ⟨φ, ?_⟩
  calc
    finrank k F = n + finrank k K :=
      (evalVec F t).finrank_range_add_finrank_ker.symm
    _ ≤ n + n * finrank k (LinearMap.range (d φ)) :=
      Nat.add_le_add le_rfl hker

private theorem exists_joint_minor
    (F : Submodule k (Module.End k T)) (t₀ : T) (φ₀ : Dual k T) :
    ∃ p : MvPolynomial (Dual k (T × Dual k T)) k,
      pairEval t₀ φ₀ p ≠ 0 ∧
      ∀ (t : T) (φ : Dual k T), pairEval t φ p ≠ 0 →
        finrank k (LinearMap.range (joint F t₀ φ₀)) ≤
          finrank k (LinearMap.range (joint F t φ)) := by
  classical
  let S := LinearMap.range (joint F t₀ φ₀)
  let n := finrank k S
  obtain ⟨B, c, hc⟩ := exists_detected_basis S
  have hlift (i : Fin n) : ∃ a : F, joint F t₀ φ₀ a = (B i).val :=
    (B i).property
  choose a ha using hlift
  let D (j : Fin n) : (T × Dual k T) →ₗ[k] T × Dual k T :=
    { toFun := fun x => ((a j).val x.1, x.2.comp (a j).val)
      map_add' := fun x y => Prod.ext ((a j).val.map_add x.1 y.1) rfl
      map_smul' := fun r x => Prod.ext ((a j).val.map_smul r x.1) rfl }
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Dual k (T × Dual k T)) k) :=
    Matrix.of fun i j => MvPolynomial.X ((c i).comp (D j))
  have hev (t : T) (φ : Dual k T) :
      pairEval t φ M.det =
        (Matrix.of fun i j => c i (joint F t φ (a j))).det := by
    unfold pairEval
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    change MvPolynomial.eval (fun f : Dual k (T × Dual k T) => f (t, φ))
      (MvPolynomial.X ((c i).comp (D j))) = c i (joint F t φ (a j))
    rw [MvPolynomial.eval_X] <;> rfl
  refine ⟨M.det, ?_, ?_⟩
  · rw [hev]
    simp only [ha]
    exact hc
  · intro t φ hp
    rw [hev] at hp
    exact finrank_ge_of_det (LinearMap.range (joint F t φ)) c
      (fun j => joint F t φ (a j)) (fun j => ⟨a j, rfl⟩) hp

private theorem sqrt_rank_bound (ℓ e : ℝ) (hℓ : 0 < ℓ) (he : 0 ≤ e) :
    2 * Real.sqrt e - 1 ≤ ℓ + e / ℓ - 1 := by
  have hs : (2 * Real.sqrt e - ℓ) * ℓ ≤ e := by
    nlinarith [sq_nonneg (ℓ - Real.sqrt e), Real.sq_sqrt he]
  have h := (le_div_iff₀ hℓ).mpr hs
  linarith

theorem joint_finrank_generic_lower [Infinite k]
    (F : Submodule k (Module.End k T)) (hF : F ≠ ⊥) :
    ∃ (t₀ : T) (φ₀ : Dual k T) (p : MvPolynomial (Dual k (T × Dual k T)) k),
      (∀ b : T, finrank k (LinearMap.range (evalVec F b)) ≤
        finrank k (LinearMap.range (evalVec F t₀))) ∧
      pairEval t₀ φ₀ p ≠ 0 ∧
      let ℓ : ℝ := finrank k (LinearMap.range (evalVec F t₀))
      let e : ℝ := finrank k F
      0 < ℓ ∧
      2 * Real.sqrt e - 1 ≤ ℓ + e / ℓ - 1 ∧
      ∀ (t : T) (φ : Dual k T), pairEval t φ p ≠ 0 →
        ℓ + e / ℓ - 1 ≤ (finrank k (LinearMap.range (joint F t φ)) : ℝ) := by
  classical
  obtain ⟨t₀, hmax⟩ := exists_max_nat
    (fun t : T => finrank k (LinearMap.range (evalVec F t)))
    (finrank k T) (fun t => (LinearMap.range (evalVec F t)).finrank_le)
  have hpos := maximal_rank_pos F hF t₀ hmax
  obtain ⟨φ₀, hφ₀⟩ := exists_large_dual_rank F t₀ hmax
  obtain ⟨p, hp₀, hp⟩ := exists_joint_minor F t₀ φ₀
  let ℓ : ℝ := finrank k (LinearMap.range (evalVec F t₀))
  let e : ℝ := finrank k F
  let r : ℝ := finrank k (LinearMap.range
    ((evalDual F φ₀).domRestrict (LinearMap.ker (evalVec F t₀))))
  have hℓ : 0 < ℓ := by
    dsimp only [ℓ]
    exact_mod_cast hpos
  have he : 0 ≤ e := by
    dsimp only [e]
    positivity
  have hr : e ≤ ℓ + ℓ * r := by
    dsimp only [e, ℓ, r]
    exact_mod_cast hφ₀
  have hdiv : e / ℓ ≤ r + 1 := by
    apply (div_le_iff₀ hℓ).mpr
    nlinarith [hr]
  have hbase :
      ℓ + e / ℓ - 1 ≤ (finrank k (LinearMap.range (joint F t₀ φ₀)) : ℝ) := by
    rw [joint_finrank, Nat.cast_add]
    change ℓ + e / ℓ - 1 ≤ ℓ + r
    linarith only [hdiv]
  refine ⟨t₀, φ₀, p, hmax, hp₀, hℓ, sqrt_rank_bound ℓ e hℓ he, ?_⟩
  intro t φ hne
  apply hbase.trans
  exact_mod_cast hp t φ hne

end RankCriteria.Joint

end
