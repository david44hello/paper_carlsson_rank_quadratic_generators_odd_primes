-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Relations

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v w z

variable {k : Type u} [Field k]
variable {D : Type v} [AddCommGroup D] [Module k D]
variable {T : Type w} [AddCommGroup T] [Module k T]
variable {ι : Type z}

private def adMap (P : Module.End k T) : Module.End k (Module.End k T) where
  toFun := commutator P
  map_add' A B := by
    unfold commutator
    rw [mul_add, add_mul]
    abel
  map_smul' c A := by
    change P * (c • A) - (c • A) * P = c • (P * A - A * P)
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem commutator_add (P A B : Module.End k T) :
    commutator P (A + B) = commutator P A + commutator P B :=
  map_add (adMap P) A B

private theorem commutator_mul (P A B : Module.End k T) :
    commutator P (A * B) =
      commutator P A * B + A * commutator P B := by
  simp only [commutator, sub_mul, mul_sub, mul_assoc]
  abel

private theorem commutator_swap (P A : Module.End k T) :
    commutator P A = -adMap A P := by
  change P * A - A * P = -(A * P - P * A)
  rw [neg_sub]

private theorem mixed_product
    (X Y : D →ₗ[k] Module.End k T) (η : D →ₗ[k] D →ₗ[k] k)
    (hc : ∀ u v, Commute (X u) (X v)) (hm : Mixed X Y η)
    (u v w : D) :
    adMap (X w) (X u * Y v + Y u * X v) =
      -adMap (Y w) (X u * X v) - X (η v w • u + η u w • v) := by
  have hzero (t : D) : commutator (X w) (X t) = 0 :=
    sub_eq_zero.mpr (hc w t).eq
  have hmix (t : D) :
      commutator (X w) (Y t) =
        commutator (X t) (Y w) - η t w • (1 : Module.End k T) := by
    rw [← hm t w]
    abel
  change commutator (X w) (X u * Y v + Y u * X v) =
    -commutator (Y w) (X u * X v) - X (η v w • u + η u w • v)
  rw [commutator_add, commutator_mul, commutator_mul,
    hzero u, hzero v, hmix v, hmix u, map_add, map_smul, map_smul]
  simp only [commutator, zero_mul, mul_zero, sub_mul, mul_sub,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc]
  abel

theorem relation_main [Fintype ι]
    (X Y : D →ₗ[k] Module.End k T) (η : D →ₗ[k] D →ₗ[k] k)
    (hc : ∀ u v, Commute (X u) (X v)) (hm : Mixed X Y η)
    (a b : ι → D) (hq : (∑ i, X (a i) * X (b i)) = 0) :
    (∀ w, commutator (implementer X Y a b) (X w) = X (relationMap η a b w)) ∧
    ∀ S ∈ components X,
      (fun w t => S (relationMap η a b w) t + S w (relationMap η a b t)) ∈
        components X := by
  have hmain (w : D) :
      commutator (implementer X Y a b) (X w) = X (relationMap η a b w) := by
    rw [commutator_swap]
    unfold implementer relationMap
    rw [map_sum, LinearMap.sum_apply, map_sum]
    simp only [mixed_product X Y η hc hm, LinearMap.add_apply,
      LinearMap.smulRight_apply, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [← map_sum, hq, map_zero, neg_zero, zero_sub, neg_neg]
  refine ⟨hmain, ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  refine ⟨ℓ.comp (adMap (implementer X Y a b)), ?_⟩
  funext w t
  change ℓ (commutator (implementer X Y a b) (X w * X t)) =
    ℓ (X (relationMap η a b w) * X t) +
      ℓ (X w * X (relationMap η a b t))
  rw [commutator_mul, hmain w, hmain t, map_add]

private theorem linearVar_basis (B : Module.Basis ι k D) (i : ι) :
    linearVar B (B i) = MvPolynomial.X i := by
  simp [linearVar]

private def commutingSubalgebra (s : Set (Module.End k T)) :
    Subalgebra k (Module.End k T) where
  carrier := {A | ∀ B ∈ s, Commute A B}
  mul_mem' := by
    intro A B hA hB C hC
    exact (hA C hC).mul_left (hB C hC)
  add_mem' := by
    intro A B hA hB C hC
    exact (hA C hC).add_left (hB C hC)
  one_mem' := by
    intro A _
    change 1 * A = A * 1
    rw [one_mul, mul_one]
  zero_mem' := by
    intro A _
    change 0 * A = A * 0
    rw [zero_mul, mul_zero]
  algebraMap_mem' := by
    intro c A _
    exact Algebra.commutes c A

private theorem polynomial_evaluation (B : Module.Basis ι k D)
    (X : D →ₗ[k] Module.End k T) (hc : ∀ u v, Commute (X u) (X v)) :
    ∃ ev : MvPolynomial ι k →ₐ[k] Module.End k T,
      ∀ i, ev (MvPolynomial.X i) = X (B i) := by
  let C := commutingSubalgebra (Set.range X)
  let Z := commutingSubalgebra (C : Set (Module.End k T))
  have hC (w : D) : X w ∈ C := by
    rintro _ ⟨v, rfl⟩
    exact hc w v
  have hZ (w : D) : X w ∈ Z := by
    intro A hA
    have h : Commute A (X w) := hA (X w) ⟨w, rfl⟩
    exact h.symm
  have hcomm (A B : Z) : A * B = B * A := by
    apply Subtype.ext
    have hB : B.val ∈ C := by
      rintro _ ⟨w, rfl⟩
      exact B.property (X w) (hC w)
    have h : Commute A.val B.val := A.property B.val hB
    exact h.eq
  letI : CommSemiring ↥Z :=
    { (inferInstance : Semiring ↥Z) with
      mul_comm := hcomm }
  let g : ι → Z := fun i => ⟨X (B i), hZ (B i)⟩
  refine ⟨Z.val.comp (MvPolynomial.aeval g), ?_⟩
  intro i
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

private theorem polynomial_derivation (g : ι → MvPolynomial ι k) :
    ∃ δ : Derivation k (MvPolynomial ι k) (MvPolynomial ι k),
      ∀ i, δ (MvPolynomial.X i) = g i := by
  first
  | refine ⟨MvPolynomial.mkDerivation k g, ?_⟩
  | refine ⟨MvPolynomial.mkDerivation g, ?_⟩
  | refine ⟨MvPolynomial.mkDerivation k (MvPolynomial ι k) g, ?_⟩
  intro i
  simp

private theorem polynomial_leibniz
    (δ : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (f g : MvPolynomial ι k) :
    δ (f * g) = δ f * g + f * δ g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

private theorem polynomial_constant
    (δ : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (c : k) : δ (MvPolynomial.C c) = 0 := by
  change δ (algebraMap k (MvPolynomial ι k) c) = 0
  exact δ.map_algebraMap c

private theorem linearVar_homogeneous (B : Module.Basis ι k D) (w : D) :
    (linearVar B w).IsHomogeneous 1 := by
  have hspan : Submodule.span k (Set.range B) ≤
      (MvPolynomial.homogeneousSubmodule ι k 1).comap (linearVar B) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change (linearVar B (B i)).IsHomogeneous 1
    rw [linearVar_basis]
    apply MvPolynomial.isHomogeneous_X
  rw [B.span_eq] at hspan
  exact hspan (show w ∈ (⊤ : Submodule k D) by simp)

private theorem polynomial_preserves_degree
    (δ : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (hX : ∀ i, (δ (MvPolynomial.X i)).IsHomogeneous 1)
    (n : ℕ) (f : MvPolynomial ι k) (hf : f.IsHomogeneous n) :
    (δ f).IsHomogeneous n := by
  classical
  let good (p : MvPolynomial ι k) (m : ℕ) : Prop :=
    p.IsHomogeneous m ∧ (δ p).IsHomogeneous m
  have hC (c : k) : good (MvPolynomial.C c) 0 := by
    refine ⟨?_, ?_⟩
    · apply MvPolynomial.isHomogeneous_C
    · rw [polynomial_constant]
      exact (MvPolynomial.homogeneousSubmodule ι k 0).zero_mem
  have hmul {p q : MvPolynomial ι k} {r s : ℕ}
      (hp : good p r) (hq : good q s) : good (p * q) (r + s) := by
    refine ⟨hp.1.mul hq.1, ?_⟩
    rw [polynomial_leibniz]
    exact (hp.2.mul hq.1).add (hp.1.mul hq.2)
  have hvar (i : ι) : good (MvPolynomial.X i) 1 := by
    refine ⟨?_, hX i⟩
    apply MvPolynomial.isHomogeneous_X
  have hpow (i : ι) (r : ℕ) :
      good ((MvPolynomial.X i : MvPolynomial ι k) ^ r) r := by
    induction r with
    | zero =>
        rw [pow_zero]
        simpa only [map_one] using hC 1
    | succ r ih =>
        rw [pow_succ]
        exact hmul ih (hvar i)
  have hmon (e : ι →₀ ℕ) :
      ∃ m, ∀ c : k, good (MvPolynomial.monomial e c) m := by
    refine Finsupp.induction e ?_ ?_
    · exact ⟨0, fun c => hC c⟩
    · intro i r e _ _ ih
      obtain ⟨m, hm⟩ := ih
      refine ⟨r + m, ?_⟩
      intro c
      have h := hmul (hpow i r) (hm c)
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
        one_mul] at h
      exact h
  have hterm (e : ι →₀ ℕ) (he : e ∈ f.support) (c : k) :
      (δ (MvPolynomial.monomial e c)).IsHomogeneous n := by
    obtain ⟨m, h⟩ := hmon e
    have hm : (MvPolynomial.monomial e (1 : k)).IsHomogeneous m :=
      (h 1).1
    have he' : e ∈ (MvPolynomial.monomial e (1 : k)).support := by
      first
      | simp <;> done
      | simp [MvPolynomial.support_monomial] <;> done
      | simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial]
    have hmn : m = n := by
      first
      | exact (@hm e he').symm.trans (@hf e he)
      | exact (@hm e (by simpa using he')).symm.trans
          (@hf e (by simpa using he))
      | exact (@hm e (MvPolynomial.mem_support_iff.mp he')).symm.trans
          (@hf e (MvPolynomial.mem_support_iff.mp he))
    subst m
    exact (h c).2
  have hsum (s : Finset (ι →₀ ℕ)) (p : (ι →₀ ℕ) → MvPolynomial ι k)
      (hp : ∀ e ∈ s, (p e).IsHomogeneous n) :
      (∑ e ∈ s, p e).IsHomogeneous n := by
    change (∑ e ∈ s, p e) ∈ MvPolynomial.homogeneousSubmodule ι k n
    exact Submodule.sum_mem _ hp
  rw [f.as_sum, map_sum]
  apply hsum
  intro e he
  exact hterm e he _

private theorem polynomial_intertwining
    (ev : MvPolynomial ι k →ₐ[k] Module.End k T)
    (δ : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (P : Module.End k T)
    (hX : ∀ i, ev (δ (MvPolynomial.X i)) =
      commutator P (ev (MvPolynomial.X i))) :
    ∀ f, ev (δ f) = commutator P (ev f) := by
  intro f
  induction f using MvPolynomial.induction_on
  · rename_i c
    rw [polynomial_constant, map_zero]
    change 0 = commutator P (ev (algebraMap k (MvPolynomial ι k) c))
    rw [AlgHom.commutes, commutator, Algebra.commutes c P, sub_self]
  · simp only [map_add, commutator_add, *]
  · rw [polynomial_leibniz]
    simp only [map_add, map_mul, commutator_mul, *]

theorem symmetric_lift (B : Module.Basis ι k D)
    (X : D →ₗ[k] Module.End k T) (hc : ∀ u v, Commute (X u) (X v))
    (d : Module.End k D) (P : Module.End k T)
    (hp : ∀ w, commutator P (X w) = X (d w)) :
    ∃ (ev : MvPolynomial ι k →ₐ[k] Module.End k T)
      (δ : Derivation k (MvPolynomial ι k) (MvPolynomial ι k)),
      (∀ w, ev (linearVar B w) = X w) ∧
      (∀ w, δ (linearVar B w) = linearVar B (d w)) ∧
      (∀ f, ev (δ f) = commutator P (ev f)) ∧
      (∀ f, ev f = 0 → ev (δ f) = 0) ∧
      ∀ (n : ℕ) (f : MvPolynomial ι k),
        f.IsHomogeneous n → (δ f).IsHomogeneous n := by
  obtain ⟨ev, hevX⟩ := polynomial_evaluation B X hc
  obtain ⟨δ, hδX⟩ :=
    polynomial_derivation (fun i => linearVar B (d (B i)))
  have hev : ∀ w, ev (linearVar B w) = X w := by
    have h : ev.toLinearMap.comp (linearVar B) = X := by
      apply B.ext
      intro i
      change ev (linearVar B (B i)) = X (B i)
      rw [linearVar_basis, hevX]
    exact fun w => DFunLike.congr_fun h w
  have hδ : ∀ w, δ (linearVar B w) = linearVar B (d w) := by
    have h : δ.toLinearMap.comp (linearVar B) = (linearVar B).comp d := by
      apply B.ext
      intro i
      change δ (linearVar B (B i)) = linearVar B (d (B i))
      rw [linearVar_basis, hδX]
    exact fun w => DFunLike.congr_fun h w
  have hinter : ∀ f, ev (δ f) = commutator P (ev f) := by
    apply polynomial_intertwining ev δ P
    intro i
    rw [hδX, hev, hevX, hp]
  refine ⟨ev, δ, hev, hδ, hinter, ?_, ?_⟩
  · intro f hf
    rw [hinter, hf]
    simp [commutator]
  · apply polynomial_preserves_degree δ
    intro i
    rw [hδX]
    exact linearVar_homogeneous B (d (B i))

private theorem ad_stable_power (P : Module.End k T)
    (M : Submodule k (Module.End k T))
    (hM : M ≤ M.comap (adMap P)) (n : ℕ) :
    M ^ (n + 1) ≤ (M ^ (n + 1)).comap (adMap P) := by
  induction n with
  | zero =>
      simpa only [zero_add, pow_one] using hM
  | succ n ih =>
      rw [pow_succ M (n + 1)]
      refine Submodule.mul_le.mpr ?_
      intro A hA B hB
      have hdA : commutator P A ∈ M ^ (n + 1) := ih hA
      have hdB : commutator P B ∈ M := hM hB
      change commutator P (A * B) ∈ M ^ (n + 1) * M
      rw [commutator_mul]
      exact Submodule.add_mem _ (Submodule.mul_mem_mul hdA hB)
        (Submodule.mul_mem_mul hA hdB)

private theorem ad_stable_augPower (X : D →ₗ[k] Module.End k T)
    (d : Module.End k D) (P : Module.End k T)
    (hp : ∀ w, commutator P (X w) = X (d w)) (n : ℕ) :
    augPower X n ≤ (augPower X n).comap (adMap P) := by
  have hr : LinearMap.range X ≤ (LinearMap.range X).comap (adMap P) := by
    rintro _ ⟨w, rfl⟩
    change commutator P (X w) ∈ LinearMap.range X
    exact ⟨d w, (hp w).symm⟩
  let N : Submodule k (Module.End k T) :=
    ⨆ m : ℕ, (LinearMap.range X) ^ (m + 1)
  have hN : N ≤ N.comap (adMap P) := by
    refine iSup_le ?_
    intro m
    have hm : (LinearMap.range X) ^ (m + 1) ≤ N :=
      le_iSup (fun j : ℕ => (LinearMap.range X) ^ (j + 1)) m
    intro A hA
    change adMap P A ∈ N
    apply hm
    exact ad_stable_power P (LinearMap.range X) hr m hA
  exact ad_stable_power P N hN n

theorem graded_action (X : D →ₗ[k] Module.End k T)
    (d : Module.End k D) (P : Module.End k T)
    (hp : ∀ w, commutator P (X w) = X (d w)) :
    (∀ A B, commutator P (A * B) =
      commutator P A * B + A * commutator P B) ∧
    ∀ n : ℕ, ∃ δ : Module.End k ↥(augPower X n),
      (∀ A, (δ A).val = commutator P A.val) ∧
      ∃ g : Module.End k (↥(augPower X n) ⧸ nextLayer X n),
        ∀ A, g ((nextLayer X n).mkQ A) = (nextLayer X n).mkQ (δ A) := by
  refine ⟨commutator_mul P, ?_⟩
  intro n
  have hs := ad_stable_augPower X d P hp
  let δ : Module.End k ↥(augPower X n) :=
    ((adMap P).comp (augPower X n).subtype).codRestrict
      (augPower X n) (fun A => hs n A.property)
  have hδ (A : augPower X n) : (δ A).val = commutator P A.val := rfl
  have hnext : nextLayer X n ≤ (nextLayer X n).comap δ := by
    intro A hA
    change (δ A).val ∈ augPower X (n + 1)
    rw [hδ]
    exact hs (n + 1) (show A.val ∈ augPower X (n + 1) from hA)
  refine ⟨δ, hδ, (nextLayer X n).mapQ (nextLayer X n) δ hnext, ?_⟩
  intro A
  rfl

theorem relation_dual (X Y : D →ₗ[k] Module.End k T) (η : D →ₗ[k] D →ₗ[k] k)
    (hc : ∀ u v, Commute (X u) (X v)) (hm : Mixed X Y η)
    (u y : D) (huy : X u * X y = 0) (S : D → D → k) (hs : S ∈ components X) :
    symPair (S u) (η y) + symPair (S y) (η u) ∈ components X := by
  let a : Unit → D := fun _ => u
  let b : Unit → D := fun _ => y
  have hq : (∑ i, X (a i) * X (b i)) = 0 := by
    simpa [a, b] using huy
  have h := (relation_main X Y η hc hm a b hq).2 S hs
  have hd (w : D) : relationMap η a b w = η y w • u + η u w • y := by
    simp [relationMap, a, b]
  have heq :
      symPair (S u) (η y) + symPair (S y) (η u) =
        (fun w t => S (relationMap η a b w) t + S w (relationMap η a b t)) := by
    obtain ⟨ℓ, rfl⟩ := hs
    funext w t
    simp only [Pi.add_apply, symPair, hd, map_add, map_smul, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, smul_eq_mul]
    rw [(hc w u).eq, (hc w y).eq]
    ring
  rw [heq]
  exact h

end RankCriteria.Relations
end
end
