-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section

namespace RankCriteria.MaxRank

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {K X D V : Type*} [Field K]
variable [AddCommGroup X] [Module K X]
variable [AddCommGroup D] [Module K D]
variable [AddCommGroup V] [Module K V]

private theorem pencil_coordinates
    {ι : Type*} [DecidableEq ι] (v : ι → V)
    (hv : LinearIndependent K v) :
    ∃ φ : ι → V →ₗ[K] K, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  classical
  have hs : LinearIndepOn K id (Set.range v) := hv.linearIndepOn_id
  let b := Module.Basis.extend hs
  have hex (i : ι) : ∃ j, b j = v i := by
    refine ⟨⟨v i, hs.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩, ?_⟩
    simp [b]
  choose e he using hex
  have hinj : Function.Injective e := by
    intro i j hij
    apply hv.injective
    rw [← he i, ← he j, hij]
  refine ⟨fun i => b.coord (e i), ?_⟩
  intro i j
  change b.repr (v j) (e i) = _
  rw [← he j, b.repr_self, Finsupp.single_apply]
  simp [hinj.eq_iff, eq_comm]

private theorem independent_of_coordinate_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V) (φ : ι → V →ₗ[K] K)
    (hdet : (Matrix.of (fun i j => φ i (v j))).det ≠ 0) :
    LinearIndependent K v := by
  let M : Matrix ι ι K := Matrix.of fun i j => φ i (v j)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hzero : M.mulVec c = 0 := by
    funext j
    change (∑ k, φ j (v k) * c k) = 0
    have hj := congrArg (φ j) hc
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero, mul_comm] using hj
  have hc0 : c = 0 := by
    calc
      c = (1 : Matrix ι ι K).mulVec c := by rw [Matrix.one_mulVec]
      _ = (M⁻¹ * M).mulVec c := by rw [Matrix.nonsing_inv_mul M hu]
      _ = (M⁻¹).mulVec (M.mulVec c) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact congrFun hc0 i

theorem finite_dependent_pencil
    {ι : Type*} [Fintype ι] (v w : ι → V)
    (hv : LinearIndependent K v) :
    {t : K | ¬ LinearIndependent K (fun i => v i + t • w i)}.Finite := by
  classical
  obtain ⟨φ, hφ⟩ := pencil_coordinates v hv
  let P : Matrix ι ι (Polynomial K) := Matrix.of fun i j =>
    Polynomial.C (φ i (v j)) + Polynomial.X * Polynomial.C (φ i (w j))
  let M (t : K) : Matrix ι ι K := Matrix.of fun i j =>
    φ i (v j + t • w j)
  have heval (t : K) : Polynomial.eval t P.det = (M t).det := by
    change (Polynomial.evalRingHom t) P.det = (M t).det
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change Polynomial.eval t
      (Polynomial.C (φ i (v j)) + Polynomial.X * Polynomial.C (φ i (w j))) =
      φ i (v j + t • w j)
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, map_add, map_smul, smul_eq_mul]
  have hM0 : M 0 = 1 := by
    ext i j
    change φ i (v j + (0 : K) • w j) = (1 : Matrix ι ι K) i j
    rw [zero_smul, add_zero, hφ, Matrix.one_apply]
  have hP : P.det ≠ 0 := by
    intro h
    have h0 := heval 0
    simp [h, hM0] at h0
  refine P.det.roots.toFinset.finite_toSet.subset ?_
  intro t ht
  change ¬ LinearIndependent K (fun i => v i + t • w i) at ht
  change t ∈ P.det.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  change Polynomial.eval t P.det = 0
  rw [heval]
  by_contra hne
  exact ht (independent_of_coordinate_det (fun i => v i + t • w i) φ hne)

private theorem independent_option_of_notMem
    {ι : Type*} [Fintype ι] (p : Submodule K V)
    (b : ι → p) (hb : LinearIndependent K b)
    (u : V) (hu : u ∉ p) :
    LinearIndependent K
      (fun i : Option ι => i.elim u (fun j => (b j : V))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fintype.sum_option] at hc
  change c none • u + ∑ j, c (some j) • (b j : V) = 0 at hc
  have h0 : c none = 0 := by
    by_contra hne
    have hm : c none • u ∈ p := by
      rw [← eq_neg_iff_add_eq_zero] at hc
      rw [hc]
      exact p.neg_mem (p.sum_mem fun j _ => p.smul_mem _ (b j).property)
    apply hu
    simpa [smul_smul, hne] using p.smul_mem (c none)⁻¹ hm
  rw [h0, zero_smul, zero_add] at hc
  have hs : ∑ j, c (some j) • b j = 0 := by
    apply p.subtype_injective
    rw [map_sum, map_zero]
    simp only [map_smul]
    exact hc
  cases i with
  | none => exact h0
  | some j =>
    exact Fintype.linearIndependent_iff.mp hb (fun k => c (some k)) hs j

private theorem card_le_of_rank_le
    {ι : Type*} [Fintype ι] (p q : Submodule K V)
    [FiniteDimensional K p]
    (h : Module.rank K q ≤ Module.rank K p)
    (v : ι → V) (hv : LinearIndependent K v)
    (hq : ∀ i, v i ∈ q) :
    Fintype.card ι ≤ Module.finrank K p := by
  classical
  let g : ι → q := fun i => ⟨v i, hq i⟩
  have hg : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hz := congrArg q.subtype hc
    simp only [map_sum, map_smul, map_zero] at hz
    exact Fintype.linearIndependent_iff.mp hv c hz i
  have hle := hg.cardinal_lift_le_rank.trans (Cardinal.lift_le.mpr h)
  rw [← Module.finrank_eq_rank] at hle
  generalize Module.finrank K p = n at hle ⊢
  simpa [Cardinal.mk_fintype] using hle

theorem map_ker_le_range_of_max_rank
    [Infinite K] (A : X →ₗ[K] D →ₗ[K] V) (x : X)
    [FiniteDimensional K (LinearMap.range (A x))]
    (hmax : ∀ z : X, Module.rank K (LinearMap.range (A z)) ≤
      Module.rank K (LinearMap.range (A x))) (y : X) :
    Submodule.map (A y) (LinearMap.ker (A x)) ≤
      LinearMap.range (A x) := by
  classical
  rintro _ ⟨u, hu, rfl⟩
  have hxu : A x u = 0 := LinearMap.mem_ker.mp hu
  by_contra hout
  let p := LinearMap.range (A x)
  let n := Module.finrank K p
  let b : Module.Basis (Fin n) K p := Module.finBasis K p
  have hlift (i : Fin n) : ∃ d : D, A x d = (b i : V) :=
    (b i).property
  choose d hd using hlift
  let v : Option (Fin n) → V :=
    fun i => i.elim (A y u) (fun j => (b j : V))
  let w : Option (Fin n) → V :=
    fun i => i.elim (0 : V) (fun j => A y (d j))
  have hv : LinearIndependent K v :=
    independent_option_of_notMem p b b.linearIndependent (A y u) hout
  obtain ⟨t, ht⟩ :=
    ((finite_dependent_pencil v w hv).insert 0).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_setOf_eq, not_or, not_not] at ht
  have ht0 : t ≠ 0 := ht.1
  let f : Option (Fin n) → V := fun i => v i + t • w i
  have hf : LinearIndependent K f := ht.2
  let q := LinearMap.range (A (x + t • y))
  have hmem (i : Option (Fin n)) : f i ∈ q := by
    cases i with
    | none =>
      change A y u + t • (0 : V) ∈ q
      rw [smul_zero, add_zero]
      have hm : t • A y u ∈ q := by
        refine ⟨u, ?_⟩
        simp [hxu]
      simpa [smul_smul, ht0] using q.smul_mem t⁻¹ hm
    | some j =>
      refine ⟨d j, ?_⟩
      change A (x + t • y) (d j) = (b j : V) + t • A y (d j)
      simp [hd]
  have hle := card_le_of_rank_le p q (hmax (x + t • y)) f hf hmem
  change Fintype.card (Option (Fin n)) ≤ n at hle
  rw [Fintype.card_option, Fintype.card_fin] at hle
  exact Nat.not_succ_le_self n hle

theorem map_ker_le_range_of_max_finrank
    [Infinite K] [FiniteDimensional K D]
    (A : X →ₗ[K] D →ₗ[K] V) (x : X)
    (hmax : ∀ z : X, Module.finrank K (LinearMap.range (A z)) ≤
      Module.finrank K (LinearMap.range (A x))) (y : X) :
    Submodule.map (A y) (LinearMap.ker (A x)) ≤
      LinearMap.range (A x) := by
  apply map_ker_le_range_of_max_rank A x _ y
  intro z
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank]
  exact_mod_cast hmax z

end RankCriteria.MaxRank
end
