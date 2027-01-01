-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.NilProducts

open Module

variable {k A W : Type*} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup W] [Module k W]

private theorem restrict_span (f : A →ₗ[k] W) (I : Ideal A) (y : A)
    (S : Set A)
    (hS : ∀ a ∈ S, a ∈ I ∨ f (y * a) = 0)
    (hker : ∀ a, f (y * a) = 0 → a ∈ S)
    (z : A) (hz : z ∈ I) (hu : z ∈ Submodule.span k S) :
    z ∈ Submodule.span k {v | v ∈ I ∧ v ∈ S} := by
  let U : Set A := {v | v ∈ I ∧ v ∈ S}
  have inc : ∀ v ∈ Submodule.span k U, v ∈ I := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha => exact ha.1
    | zero => exact I.zero_mem
    | add a c _ _ ha hc => exact I.add_mem ha hc
    | smul r a _ ha =>
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ ha
  have dec : ∀ v ∈ Submodule.span k S,
      ∃ t ∈ Submodule.span k U, f (y * v) = f (y * t) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha =>
      rcases hS a ha with hi | h0
      · exact ⟨a, Submodule.subset_span (show a ∈ U from ⟨hi, ha⟩), rfl⟩
      · exact ⟨0, (Submodule.span k U).zero_mem, by simpa using h0⟩
    | zero =>
      exact ⟨0, (Submodule.span k U).zero_mem, rfl⟩
    | add a c _ _ ha hc =>
      obtain ⟨u, hu', h1⟩ := ha
      obtain ⟨v, hv', h2⟩ := hc
      refine ⟨u + v, (Submodule.span k U).add_mem hu' hv', ?_⟩
      simp only [mul_add, map_add, h1, h2]
    | smul r a _ ha =>
      obtain ⟨u, hu', h1⟩ := ha
      refine ⟨r • u, (Submodule.span k U).smul_mem r hu', ?_⟩
      simp only [mul_smul_comm, map_smul, h1]
  obtain ⟨t, ht, he⟩ := dec z hu
  have hs : z - t ∈ S := by
    apply hker
    rw [mul_sub, map_sub, he, sub_self]
  have hsub : z - t ∈ Submodule.span k U :=
    Submodule.subset_span (show z - t ∈ U from ⟨I.sub_mem hz (inc t ht), hs⟩)
  simpa only [sub_add_cancel] using (Submodule.span k U).add_mem hsub ht

private theorem expand_span {ι : Type*} [Fintype ι]
    (T : Set A) (z : ι → A)
    (hz : ∀ i, z i ∈ Submodule.span k T)
    (h : ∀ u : ι → A, (∀ i, u i ∈ T) → (∏ i, u i) = 0) :
    (∏ i, z i) = 0 := by
  classical
  have aux (s : Finset ι) : ∀ u : ι → A,
      (∀ i, u i ∈ Submodule.span k T) →
      (∀ i, i ∉ s → u i ∈ T) → (∏ i, u i) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro u _ hout
      exact h u (fun i => hout i (by simp))
    | @insert i s hi ih =>
      intro u hu hout
      let p := ∏ j ∈ Finset.univ.erase i, u j
      have hrep (a : A) : (∏ j, Function.update u i a j) = a * p := by
        have hp : (∏ j ∈ Finset.univ.erase i, Function.update u i a j) = p := by
          unfold p
          refine Finset.prod_congr rfl ?_
          intro j hj
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Function.update_self, hp]
      have hgen (a : A) (ha : a ∈ T) : a * p = 0 := by
        rw [← hrep a]
        apply ih
        · intro j
          by_cases hji : j = i
          · subst j
            rw [Function.update_self]
            exact Submodule.subset_span ha
          · rw [Function.update_of_ne hji]
            exact hu j
        · intro j hj
          by_cases hji : j = i
          · subst j
            rw [Function.update_self]
            exact ha
          · rw [Function.update_of_ne hji]
            exact hout j (by simp [hji, hj])
      have hlin (a : A) (ha : a ∈ Submodule.span k T) : a * p = 0 := by
        induction ha using Submodule.span_induction with
        | mem a ha => exact hgen a ha
        | zero => exact zero_mul _
        | add a c _ _ ha hc =>
          rw [add_mul, ha, hc, add_zero]
        | smul r a _ ha =>
          rw [smul_mul_assoc, ha, smul_zero]
      rw [← Finset.mul_prod_erase _ u (Finset.mem_univ i)]
      exact hlin (u i) (hu i)
  exact aux Finset.univ z hz (by simp)

private theorem prod_mem_pow {ι : Type*} (I : Ideal A)
    (z : ι → A) (hz : ∀ i, z i ∈ I) (s : Finset ι) :
    (∏ i ∈ s, z i) ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,
      show (insert i s).card = s.card + 1 by simp [hi], pow_succ']
    exact Ideal.mul_mem_mul (hz i) ih

private theorem factor_prod {ι : Type*} (x : A) (j : ι → ℕ)
    (a : ι → A) (s : Finset ι) :
    (∏ i ∈ s, x ^ (j i) * a i) =
      x ^ (∑ i ∈ s, j i) * (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      ih, pow_add]
    ac_rfl

private theorem two_small (b : ℕ) (j : Fin (2*b+2) → ℕ)
    (hb : b ≤ ∑ i, j i) :
    ∃ p q, p ≠ q ∧ j p ≤ j q ∧ (b+1)*j q+b ≤ ∑ i, j i := by
  let s : Finset (Fin (2*b+2)) := Finset.univ
  have hs : s.card = 2*b+2 := by simp [s]
  have hspos : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image s j hspos
  have hcard : (s.erase p).card = 2*b+1 := by
    rw [Finset.card_erase_of_mem hp, hs]
    omega
  have hpos : (s.erase p).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image (s.erase p) j hpos
  refine ⟨p, q, (Finset.mem_erase.mp hq).1.symm,
    hpmin q (Finset.mem_erase.mp hq).2, ?_⟩
  by_cases he : j q = 0
  · simpa only [he, mul_zero, zero_add] using hb
  have h1 : 1 ≤ j q := by omega
  have hmul : b ≤ b * j q := by
    simpa using Nat.mul_le_mul_left b h1
  calc
    (b+1)*j q+b ≤ (b+1)*j q + b*j q :=
      Nat.add_le_add (le_refl _) hmul
    _ = (2*b+1)*j q := by ring
    _ = ∑ _i ∈ s.erase p, j q := by
      simp [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.erase p, j i := Finset.sum_le_sum hqmin
    _ ≤ ∑ i, j i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (by intros; exact Nat.zero_le _)

private theorem kill_two {ι : Type*} [Fintype ι]
    (x : A) (a : ι → A) (p q : ι) (hpq : p ≠ q)
    {d n : ℕ} (h : d ≤ n) (hd : x^d * a p * a q = 0) :
    x^n * (∏ i, a i) = 0 := by
  classical
  have hq : q ∈ Finset.univ.erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ _⟩
  have hpow : x^n = x^d * x^(n-d) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [hpow, ← Finset.mul_prod_erase _ a (Finset.mem_univ p),
    ← Finset.mul_prod_erase _ a hq]
  calc
    _ = (x^d * a p * a q) *
        (x^(n-d) * ∏ i ∈ (Finset.univ.erase p).erase q, a i) := by
      ac_rfl
    _ = 0 := by rw [hd, zero_mul]

private theorem many_zero (f : A →ₗ[k] W) (I : Ideal A) (y : A) (b : ℕ)
    (hshort : ∀ a : Fin (b+2) → A, (∀ i, f (y * a i) = 0) →
      ∀ w ∈ I^b, (∏ i, a i) * w = 0)
    (j : Fin (2*b+2) → ℕ) (z : Fin (2*b+2) → A)
    (hz : ∀ i, z i ∈ I)
    (hf : ∀ i, j i = 0 → f (y * z i) = 0)
    (hsmall : (∑ i, j i) < b) :
    (∏ i, z i) = 0 := by
  classical
  let t := Finset.univ.filter (fun i => j i = 0)
  have hc : (Finset.univ \ t).card ≤ ∑ i, j i := by
    calc
      (Finset.univ \ t).card =
          ∑ _i ∈ Finset.univ \ t, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ Finset.univ \ t, j i := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hne : j i ≠ 0 := by
          intro he
          exact (Finset.mem_sdiff.mp hi).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)
        omega
      _ ≤ ∑ i, j i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (by intros; exact Nat.zero_le _)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ t),
    Finset.card_univ, Fintype.card_fin] at hc
  have ht : b+2 ≤ t.card := by omega
  have pick : ∀ n : ℕ, n ≤ t.card →
      ∃ s : Finset (Fin (2*b+2)), s ⊆ t ∧ s.card = n := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset _, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨s, hst, hs⟩ := ih (by omega)
      have hne : (t \ s).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff_of_subset hst, hs]
        omega
      obtain ⟨i, hi⟩ := hne
      obtain ⟨hit, his⟩ := Finset.mem_sdiff.mp hi
      refine ⟨insert i s, ?_, ?_⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · exact hit
        · exact hst hl'
      · simp [his, hs]
  obtain ⟨s, hst, hcard⟩ := pick (b+2) ht
  let e : Fin (b+2) ≃ ↥s :=
    Fintype.equivOfCardEq (by simp [hcard])
  have hprod : (∏ i : Fin (b+2), z (e i).val) = ∏ i ∈ s, z i := by
    refine Finset.prod_bij (fun i _ => (e i).val)
      (fun i _ => (e i).property) ?_ ?_ (fun _ _ => rfl)
    · intro i _ l _ hil
      exact e.injective (Subtype.ext hil)
    · intro l hl
      obtain ⟨i, hi⟩ := e.surjective ⟨l, hl⟩
      exact ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩
  have hzero : ∀ i : Fin (b+2), f (y * z (e i).val) = 0 := by
    intro i
    exact hf _ (Finset.mem_filter.mp (hst (e i).property)).2
  have hw := prod_mem_pow I z hz (Finset.univ \ s)
  have hrest : (Finset.univ \ s).card = b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s),
      Finset.card_univ, Fintype.card_fin, hcard]
    omega
  rw [hrest] at hw
  have hk := hshort (fun i => z (e i).val) hzero
    (∏ i ∈ Finset.univ \ s, z i) hw
  rw [hprod] at hk
  rw [← Finset.prod_sdiff (Finset.subset_univ s)]
  simpa only [mul_comm] using hk

/-- At least two factors are killed at the second smallest depth,
unless sufficiently many factors already have depth zero. -/
theorem products (f : A →ₗ[k] W) (I : Ideal A) (x : A) (b M : ℕ)
    (hx : x ∈ I)
    (hm : ∀ i j : ℕ, i ≤ j → ∀ a, f (x^i * a) = 0 → f (x^j * a) = 0)
    (hdouble : ∀ j < M, ∀ a c, f (x^((b+1)*j+b) * a) = 0 →
      f (x^((b+1)*j+b) * c) = 0 → x^((b+1)*j+b) * a * c = 0)
    (hshort : ∀ a : Fin (b+2) → A, (∀ i, f (x^b * a i) = 0) →
      ∀ w ∈ I^b, (∏ i, a i) * w = 0)
    (z : Fin (2*b+2) → A)
    (hz : ∀ i, z i ∈ I)
    (hu : ∀ i, z i ∈ Submodule.span k {v | ∃ j < M, ∃ a : A,
      f (x^((b+1)*j+b) * a) = 0 ∧ v = x^j * a}) :
    (∏ i, z i) = 0 := by
  classical
  let S : Set A := {v | ∃ j < M, ∃ a : A,
    f (x^((b+1)*j+b) * a) = 0 ∧ v = x^j * a}
  change ∀ i, z i ∈ Submodule.span k S at hu
  by_cases hM : M = 0
  · have hempty : S = ∅ := by
      ext v
      simp [S, hM]
    have hzero (i : Fin (2*b+2)) : z i = 0 := by
      have hi := hu i
      rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hi
      exact hi
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (2*b+2))) (hzero _)
  have hS : ∀ v ∈ S, v ∈ I ∨ f (x^b * v) = 0 := by
    rintro v ⟨j, hj, a, ha, rfl⟩
    cases j with
    | zero =>
      right
      simpa using ha
    | succ j =>
      left
      rw [pow_succ', mul_assoc, mul_comm x]
      exact I.mul_mem_left _ hx
  have hker : ∀ a, f (x^b * a) = 0 → a ∈ S := by
    intro a ha
    exact ⟨0, Nat.pos_of_ne_zero hM, a, by simpa using ha, by simp⟩
  let T : Set A := {v | v ∈ I ∧ v ∈ S}
  have htz : ∀ i, z i ∈ Submodule.span k T := by
    intro i
    exact restrict_span f I (x^b) S hS hker (z i) (hz i) (hu i)
  refine expand_span T z htz ?_
  intro u hu'
  have hui : ∀ i, u i ∈ I := fun i => (hu' i).1
  have hgen : ∀ i, ∃ j < M, ∃ a : A,
      f (x^((b+1)*j+b) * a) = 0 ∧ u i = x^j * a :=
    fun i => (hu' i).2
  let j : Fin (2*b+2) → ℕ := fun i => (hgen i).choose
  let a : Fin (2*b+2) → A := fun i => (hgen i).choose_spec.2.choose
  have hj (i : Fin (2*b+2)) : j i < M :=
    (hgen i).choose_spec.1
  have ha (i : Fin (2*b+2)) : f (x^((b+1)*j i+b) * a i) = 0 :=
    (hgen i).choose_spec.2.choose_spec.1
  have he (i : Fin (2*b+2)) : u i = x^(j i) * a i :=
    (hgen i).choose_spec.2.choose_spec.2
  by_cases hsum : b ≤ ∑ i, j i
  · obtain ⟨p, q, hpq, hle, hd⟩ := two_small b j hsum
    have hp : f (x^((b+1)*j q+b) * a p) = 0 :=
      hm _ _ (Nat.add_le_add (Nat.mul_le_mul_left (b+1) hle) (le_refl b))
        (a p) (ha p)
    have hdbl := hdouble (j q) (hj q) (a p) (a q) hp (ha q)
    calc
      (∏ i, u i) = ∏ i, x^(j i) * a i :=
        Finset.prod_congr rfl (fun i _ => he i)
      _ = x^(∑ i, j i) * (∏ i, a i) :=
        factor_prod x j a Finset.univ
      _ = 0 := kill_two x a p q hpq hd hdbl
  · refine many_zero f I (x^b) b hshort j u hui ?_ (lt_of_not_ge hsum)
    intro i hi
    rw [he i, hi, pow_zero, one_mul]
    simpa only [hi, mul_zero, zero_add] using ha i

end RankCriteria.NilProducts

end
