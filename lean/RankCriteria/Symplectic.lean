-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Symplectic

open Module

variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]
variable {n : ℕ}

private theorem form_skew (η : D →ₗ[k] D →ₗ[k] k) (ha : ∀ a, η a a = 0)
    (x y : D) : η x y = -η y x := by
  have h := ha (x + y)
  rw [map_add η, LinearMap.add_apply, map_add, map_add, ha x, ha y,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem independent_forms_surjective (f : Fin n → D →ₗ[k] k)
    (hf : LinearIndependent k f) (b : Fin n → k) :
    ∃ x : D, ∀ i, f i x = b i := by
  classical
  let F : D →ₗ[k] (Fin n → k) := LinearMap.pi f
  let S := LinearMap.range F
  let e : Fin n → Fin n → k := fun i j => if i = j then 1 else 0
  have hz (l : (Fin n → k) →ₗ[k] k) (hl : ∀ x, l (F x) = 0) :
      ∀ z, l z = 0 := by
    have hd (z : Fin n → k) : l z = ∑ i, l (e i) * z i := by
      have hs : (∑ i, z i • e i) = z := by
        funext j
        simp [Finset.sum_apply, e, smul_eq_mul, mul_ite]
      calc
        l z = l (∑ i, z i • e i) := congrArg l hs.symm
        _ = ∑ i, l (e i) * z i := by
          simp [map_sum, smul_eq_mul, mul_comm]
    have hsum : (∑ i, l (e i) • f i) = 0 := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      exact (hd (F x)).symm.trans (hl x)
    have hc : ∀ i, l (e i) = 0 :=
      Fintype.linearIndependent_iff.mp hf (fun i => l (e i)) hsum
    intro z
    rw [hd z]
    simp [hc]
  let B := Module.finBasis k ((Fin n → k) ⧸ S)
  have hb : S.mkQ b = 0 := by
    apply B.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro j
    let L := (B.coord j).comp S.mkQ
    have hL : ∀ x, L (F x) = 0 := by
      intro x
      have hx : S.mkQ (F x) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact ⟨x, rfl⟩
      change B.coord j (S.mkQ (F x)) = 0
      rw [hx, map_zero]
    exact hz L hL b
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hb
  obtain ⟨x, hx⟩ := hb
  exact ⟨x, fun i => congrFun hx i⟩

/-- Extend a family detected independently by the alternating form
to a system of orthogonal planes. -/
theorem choose_partners (η : D →ₗ[k] D →ₗ[k] k) (ha : ∀ a, η a a = 0)
    (u : Fin n → D) (hu : LinearIndependent k (fun i => η (u i)))
    (hi : ∀ i j, η (u i) (u j) = 0) :
    ∃ w : Fin n → D, (∀ i j, η (u i) (w j) = if i = j then 1 else 0) ∧
      ∀ i j, η (w i) (w j) = 0 := by
  classical
  have hex : ∀ j : Fin n, ∃ x : D, ∀ i,
      η (u i) x = if i = j then 1 else 0 := by
    intro j
    exact independent_forms_surjective (fun i => η (u i)) hu
      (fun i => if i = j then 1 else 0)
  choose v hv using hex
  let c : Fin n → Fin n → k :=
    fun i j => if i < j then η (v i) (v j) else 0
  let w : Fin n → D := fun j => v j + ∑ i, c i j • u i
  have hp : ∀ i j, η (u i) (w j) = if i = j then 1 else 0 := by
    intro i j
    simp [w, map_sum, map_smul, hi, hv]
  have evalW (i : Fin n) (x : D) :
      η (w i) x = η (v i) x + ∑ l, c l i * η (u l) x := by
    simp only [w, map_add, LinearMap.add_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have sc (a b : Fin n) :
      (∑ l, c l a * (if l = b then 1 else 0)) = c b a := by
    simp [mul_ite]
  have hlt (i j : Fin n) (hij : i < j) : η (w i) (w j) = 0 := by
    rw [evalW, form_skew η ha (v i) (w j), evalW,
      form_skew η ha (v j) (v i)]
    simp only [hv, hp, sc]
    simp [c, hij, not_lt_of_ge hij.le]
  refine ⟨w, hp, ?_⟩
  intro i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hlt i j hij
  · subst j
    exact ha _
  · rw [form_skew η ha, hlt j i hij, neg_zero]

private theorem independent_submodule_family (S : Submodule k D) :
    ∃ b : Fin (finrank k S) → D, (∀ i, b i ∈ S) ∧
      LinearIndependent k b := by
  classical
  let B := Module.finBasis k S
  refine ⟨fun i => (B i : D), fun i => (B i).property, ?_⟩
  exact B.linearIndependent.map' S.subtype (Submodule.ker_subtype S)

private theorem independent_image_lifts {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (H : Submodule k D) (f : D →ₗ[k] V) :
    ∃ u : Fin (finrank k (H.map f)) → D, (∀ i, u i ∈ H) ∧
      LinearIndependent k (fun i => f (u i)) := by
  classical
  obtain ⟨b, hb, hli⟩ := independent_submodule_family (H.map f)
  have hex : ∀ i : Fin (finrank k (H.map f)),
      ∃ x : D, x ∈ H ∧ f x = b i := by
    intro i
    exact hb i
  choose u hu he using hex
  refine ⟨u, hu, ?_⟩
  have heq : (fun i => f (u i)) = b := funext he
  rw [heq]
  exact hli

/-- An isotropic subspace supplies one plane for each direction it detects. -/
theorem choose_planes (η : D →ₗ[k] D →ₗ[k] k) (ha : ∀ a, η a a = 0)
    (H : Submodule k D) (hi : ∀ a ∈ H, ∀ b ∈ H, η a b = 0) :
    ∃ u w : Fin (finrank k (H.map η)) → D, (∀ i, u i ∈ H) ∧
      (∀ i j, η (u i) (w j) = if i = j then 1 else 0) ∧
      ∀ i j, η (w i) (w j) = 0 := by
  classical
  obtain ⟨u, hu, hli⟩ := independent_image_lifts H η
  obtain ⟨w, hp, hw⟩ := choose_partners η ha u hli
    (fun i j => hi (u i) (hu i) (u j) (hu j))
  exact ⟨u, w, hu, hp, hw⟩

private def formSum (f : Fin n → D →ₗ[k] k) :
    (Fin n → k) →ₗ[k] (D →ₗ[k] k) where
  toFun c := ∑ i, c i • f i
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    change (∑ i, (a * c i) • f i) = a • ∑ i, c i • f i
    rw [Finset.smul_sum]
    simp only [mul_smul]

/-- If the chosen planes have smaller dimension than the rank,
their common orthogonal complement contains a detected pair. -/
theorem extra_pair (η : D →ₗ[k] D →ₗ[k] k) (ha : ∀ a, η a a = 0)
    (u w : Fin n → D) (hu : ∀ i j, η (u i) (u j) = 0)
    (hw : ∀ i j, η (w i) (w j) = 0)
    (hp : ∀ i j, η (u i) (w j) = if i = j then 1 else 0)
    (hrank : 2 * n < finrank k (LinearMap.range η)) :
    ∃ a b : D, η a b ≠ 0 ∧
      ∀ i, η (u i) a = 0 ∧ η (w i) a = 0 ∧ η (u i) b = 0 ∧ η (w i) b = 0 := by
  classical
  let p : D → D := fun x =>
    x + (∑ i, η (w i) x • u i) - (∑ i, η (u i) x • w i)
  have pu (x : D) (j : Fin n) : η (u j) (p x) = 0 := by
    simp [p, map_sum, map_smul, hu, hp, smul_eq_mul, mul_ite]
  have pw (x : D) (j : Fin n) : η (w j) (p x) = 0 := by
    rw [form_skew η ha (w j) (p x)]
    simp [p, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hp, hw, smul_eq_mul, mul_ite, form_skew η ha x (w j)]
  have hfix (a : D) (hau : ∀ i, η (u i) a = 0)
      (haw : ∀ i, η (w i) a = 0) (y : D) :
      η a (p y) = η a y := by
    rw [form_skew η ha a (p y), form_skew η ha a y]
    simp [p, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hau, haw]
  by_contra hn
  have hzero (x : D) : η (p x) = 0 := by
    apply LinearMap.ext
    intro y
    change η (p x) y = 0
    rw [← hfix (p x) (pu x) (pw x) y]
    by_contra hne
    exact hn ⟨p x, p y, hne, fun i => ⟨pu x i, pw x i, pu y i, pw y i⟩⟩
  let T : ((Fin n → k) × (Fin n → k)) →ₗ[k] (D →ₗ[k] k) :=
    (formSum (fun i => η (w i))).comp (LinearMap.fst k _ _) -
      (formSum (fun i => η (u i))).comp (LinearMap.snd k _ _)
  have hle : LinearMap.range η ≤ LinearMap.range T := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(fun i => η (u i) x, fun i => η (w i) x), ?_⟩
    change (∑ i, η (u i) x • η (w i)) -
      (∑ i, η (w i) x • η (u i)) = η x
    have h := hzero x
    simp only [p, map_sub, map_add, map_sum, map_smul] at h
    rw [← sub_eq_zero.mp h]
    simp
  have hdim : finrank k (LinearMap.range T) ≤ 2 * n := by
    simpa [Module.finrank_prod, Module.finrank_pi, two_mul] using
      LinearMap.finrank_range_le T
  exact (not_le_of_gt hrank) ((Submodule.finrank_mono hle).trans hdim)

end RankCriteria.Symplectic

end
