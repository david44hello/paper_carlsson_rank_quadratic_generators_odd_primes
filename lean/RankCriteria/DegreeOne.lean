-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section
namespace RankCriteria.DegreeOne

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {p h l m n : ℕ}

private def X (p : ℕ) {h : ℕ} (i : Fin h) : R p h :=
  MonoidAlgebra.of ℤ (E p h)
    (Multiplicative.ofAdd (Pi.single i (1 : ZMod p))) - 1

private def powers (p : ℕ) {h : ℕ} (f : Fin h → ℕ) : R p h :=
  ∏ i, X p i ^ f i

private def values {p h : ℕ} (e : Exponents p h) : Fin h → ℕ :=
  fun i => (e i).val

private def total {h : ℕ} (f : Fin h → ℕ) : ℕ :=
  ∑ i, f i

private lemma monomial_eq (e : Exponents p h) :
    monomial p h e = powers p (values e) := by
  rfl

private lemma degree_eq (e : Exponents p h) :
    degree e = total (values e) := by
  rfl

private lemma total_add (f g : Fin h → ℕ) :
    total (f + g) = total f + total g := by
  simp [total, Finset.sum_add_distrib]

private lemma total_single (i : Fin h) (k : ℕ) :
    total (Pi.single i k) = k := by
  classical
  simp [total, Pi.single_apply]

private lemma total_const (h k : ℕ) :
    total (fun _ : Fin h => k) = h * k := by
  simp [total]

private lemma powers_add (f g : Fin h → ℕ) :
    powers p (f + g) = powers p f * powers p g := by
  simp [powers, pow_add, Finset.prod_mul_distrib]

private lemma powers_zero :
    powers p (0 : Fin h → ℕ) = 1 := by
  simp [powers]

private lemma powers_single (i : Fin h) (k : ℕ) :
    powers p (Pi.single i k) = X p i ^ k := by
  classical
  unfold powers
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_apply, hji, Ne.symm hji]
  · simp

private lemma X_mem (i : Fin h) :
    X p i ∈ augmentation p h := by
  apply Ideal.subset_span
  exact ⟨Multiplicative.ofAdd (Pi.single i (1 : ZMod p)), rfl⟩

private lemma X_pow_mem (i : Fin h) (k : ℕ) :
    X p i ^ k ∈ augmentation p h ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mem_mul ih (X_mem i)

private lemma powers_mem (f : Fin h → ℕ) :
    powers p f ∈ augmentation p h ^ total f := by
  classical
  suffices ∀ S : Finset (Fin h),
      (∏ i ∈ S, X p i ^ f i) ∈ augmentation p h ^ (∑ i ∈ S, f i) by
    exact this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (X_pow_mem i (f i)) ih

private lemma monomial_mem (e : Exponents p h) :
    monomial p h e ∈ augmentation p h ^ degree e := by
  rw [monomial_eq, degree_eq]
  exact powers_mem _

private lemma powers_split (f : Fin h → ℕ) (i : Fin h) (k : ℕ)
    (hk : k ≤ f i) :
    ∃ g : Fin h → ℕ, f = Pi.single i k + g ∧
      total f = k + total g ∧ powers p f = X p i ^ k * powers p g := by
  classical
  let g : Fin h → ℕ := f - Pi.single i k
  have he : f = Pi.single i k + g := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [g, Nat.add_sub_of_le hk]
    · simp [g, Pi.single_apply, hj, Ne.symm hj]
  refine ⟨g, he, ?_, ?_⟩
  · rw [he, total_add, total_single]
  · rw [he, powers_add, powers_single]

private lemma degree_le (e : Exponents p h) :
    degree e ≤ h * (p - 1) := by
  rw [degree_eq, ← total_const]
  apply Finset.sum_le_sum
  intro i _
  have hi := (e i).isLt
  change (e i).val ≤ p - 1
  omega

private def topExp (hp : p.Prime) (h : ℕ) : Exponents p h :=
  fun _ => ⟨p - 1, by have := hp.two_le; omega⟩

private lemma top_values (hp : p.Prime) :
    values (topExp hp h) = fun _ : Fin h => p - 1 := by
  rfl

private lemma top_degree (hp : p.Prime) :
    degree (topExp hp h) = h * (p - 1) := by
  rw [degree_eq, top_values, total_const]

private lemma eq_top_of_degree (hp : p.Prime) (e : Exponents p h)
    (he : h * (p - 1) ≤ degree e) : e = topExp hp h := by
  classical
  funext i
  apply Fin.ext
  change (e i).val = p - 1
  have hi := (e i).isLt
  by_contra hne
  have hlt : degree e < h * (p - 1) := by
    rw [degree_eq, ← total_const]
    apply Finset.sum_lt_sum
    · intro j _
      change (e j).val ≤ p - 1
      have := (e j).isLt
      omega
    · exact ⟨i, Finset.mem_univ i, by
        change (e i).val < p - 1
        omega⟩
  omega

private def complement (e : Exponents p h) : Fin h → ℕ :=
  fun i => p - 1 - (e i).val

private lemma values_complement (e : Exponents p h) :
    values e + complement e = fun _ : Fin h => p - 1 := by
  funext i
  have hi := (e i).isLt
  change (e i).val + (p - 1 - (e i).val) = p - 1
  omega

private lemma total_complement (e : Exponents p h) :
    degree e + total (complement e) = h * (p - 1) := by
  rw [degree_eq, ← total_add, values_complement, total_const]

private lemma complementary_product (hp : p.Prime) (e : Exponents p h) :
    powers p (complement e) * monomial p h e =
      monomial p h (topExp hp h) := by
  rw [mul_comm, monomial_eq, ← powers_add, values_complement,
    monomial_eq, top_values]

private lemma exists_bounded_total (b : Fin h → ℕ) (d : ℕ)
    (hd : d ≤ total b) :
    ∃ f : Fin h → ℕ, (∀ i, f i ≤ b i) ∧ total f = d := by
  classical
  induction d with
  | zero =>
    exact ⟨0, fun _ => Nat.zero_le _, by simp [total]⟩
  | succ d ih =>
    obtain ⟨f, hf, hfd⟩ := ih (by omega)
    have hex : ∃ i, f i < b i := by
      by_contra! hn
      have hle : total b ≤ total f :=
        Finset.sum_le_sum fun i _ => hn i
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨f + Pi.single i 1, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simp
        omega
      · simpa [Pi.single_apply, hj, Ne.symm hj] using hf j
    · rw [total_add, total_single, hfd]

private lemma exists_degree (hp : p.Prime) (d : ℕ)
    (hd : d ≤ h * (p - 1)) :
    ∃ e : Exponents p h, degree e = d := by
  obtain ⟨f, hf, hfd⟩ :=
    exists_bounded_total (fun _ : Fin h => p - 1) d
      (by rwa [total_const])
  have hp' := hp.two_le
  let e : Exponents p h := fun i => ⟨f i, by
    have := hf i
    omega⟩
  exact ⟨e, hfd⟩

private def encode (p h : ℕ) :
    (Exponents p h → ℤ) →ₗ[ℤ] R p h where
  toFun c := ∑ e, c e • monomial p h e
  map_add' c d := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' z c := by
    simp [Finset.smul_sum, mul_smul]

private lemma encode_apply (c : Exponents p h → ℤ) :
    encode p h c = ∑ e, c e • monomial p h e := rfl

private lemma encode_single (e : Exponents p h) (z : ℤ) :
    encode p h (Pi.single e z) = z • monomial p h e := by
  classical
  rw [encode_apply, Finset.sum_eq_single e]
  · simp
  · intro f _ hfe
    simp [Pi.single_apply, hfe, Ne.symm hfe]
  · simp

private def high (p h d : ℕ) : Submodule ℤ (R p h) where
  carrier := {a | ∃ c : Exponents p h → ℤ,
    (∀ e, degree e < d → c e = 0) ∧ a = encode p h c}
  zero_mem' := by
    exact ⟨0, fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro a b ⟨c, hc, rfl⟩ ⟨d', hd', rfl⟩
    refine ⟨c + d', ?_, by rw [map_add]⟩
    intro e he
    simp [hc e he, hd' e he]
  smul_mem' := by
    rintro z a ⟨c, hc, rfl⟩
    refine ⟨z • c, ?_, by rw [map_smul]⟩
    intro e he
    simp [hc e he]

private lemma monomial_high (e : Exponents p h) (d : ℕ)
    (hd : d ≤ degree e) : monomial p h e ∈ high p h d := by
  classical
  refine ⟨Pi.single e 1, ?_, by rw [encode_single, one_smul]⟩
  intro f hf
  have hne : f ≠ e := by
    intro hfe
    subst f
    omega
  simp [Pi.single_apply, hne, Ne.symm hne]

private lemma powers_high (f : Fin h → ℕ) (d : ℕ)
    (hf : ∀ i, f i < p) (hd : d ≤ total f) :
    powers p f ∈ high p h d := by
  let e : Exponents p h := fun i => ⟨f i, hf i⟩
  exact monomial_high e d hd

private lemma group_word (hp : p.Prime) (g : E p h) :
    ∃ e : Exponents p h, MonoidAlgebra.of ℤ (E p h) g =
      ∏ i, (X p i + 1) ^ (e i).val := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let e : Exponents p h := fun i =>
    ⟨(g.toAdd i).val, ZMod.val_lt _⟩
  let b : Fin h → E p h := fun i =>
    Multiplicative.ofAdd (Pi.single i (1 : ZMod p))
  have hsum (S : Finset (Fin h)) :
      Multiplicative.toAdd (∏ i ∈ S, b i ^ (e i).val) =
        ∑ i ∈ S, (e i).val • (Pi.single i (1 : ZMod p) : Fin h → ZMod p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact congrArg₂ (fun u v : Fin h → ZMod p => u + v)
        (toAdd_pow (b i) (e i).val) ih
  have hg : g = ∏ i, b i ^ (e i).val := by
    apply Multiplicative.toAdd.injective
    rw [hsum]
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_zmod_val (g.toAdd j)).symm
    · intro i _ hij
      rw [Pi.smul_apply]
      simp [Pi.single_apply, hij, Ne.symm hij]
    · simp
  refine ⟨e, ?_⟩
  rw [hg, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [map_pow, b, X, sub_add_cancel]

private lemma partial_word_high (p : ℕ) (e : Exponents p h)
    (S : Finset (Fin h)) (f : Fin h → ℕ)
    (hf : ∀ i, f i < p) (hz : ∀ i ∈ S, f i = 0) :
    powers p f * (∏ i ∈ S, (X p i + 1) ^ (e i).val) ∈ high p h 0 := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simpa using powers_high f 0 hf (Nat.zero_le _)
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc, add_pow, Finset.mul_sum,
      Finset.sum_mul]
    apply Submodule.sum_mem
    intro k hk
    have hk' := Finset.mem_range.mp hk
    let g : Fin h → ℕ := f + Pi.single i k
    have hfi : f i = 0 := hz i (Finset.mem_insert_self _ _)
    have hg : ∀ j, g j < p := by
      intro j
      by_cases hj : j = i
      · subst j
        have he := (e i).isLt
        simp [g, hfi]
        omega
      · simpa [g, Pi.single_apply, hj, Ne.symm hj] using hf j
    have hg0 : ∀ j ∈ S, g j = 0 := by
      intro j hj
      have hji : j ≠ i := by
        intro hji
        subst j
        exact hi hj
      simp [g, Pi.single_apply, hji, Ne.symm hji,
        hz j (Finset.mem_insert_of_mem hj)]
    have hm := ih g hg hg0
    have heq : powers p g = powers p f * X p i ^ k := by
      rw [show g = f + Pi.single i k from rfl, powers_add, powers_single]
    rw [heq] at hm
    rw [one_pow, mul_one]
    convert (high p h 0).smul_mem (↑((e i).val.choose k) : ℤ) hm using 1
    rw [zsmul_eq_mul, Int.cast_natCast]
    ring

private lemma group_high (hp : p.Prime) (g : E p h) :
    MonoidAlgebra.of ℤ (E p h) g ∈ high p h 0 := by
  obtain ⟨e, he⟩ := group_word hp g
  rw [he]
  have hp' := hp.pos
  have ht := partial_word_high p e Finset.univ 0
    (fun _ => hp') (fun _ _ => rfl)
  simpa [powers_zero] using ht

private lemma integral_coordinates (hp : p.Prime) :
    ∃ L : R p h ≃ₗ[ℤ] (E p h → ℤ),
      ∀ g, L (MonoidAlgebra.of ℤ (E p h) g) = Pi.single g 1 := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let T : R p h ≃+ (E p h → ℤ) :=
    { toEquiv := (MonoidAlgebra.coeffEquiv : R p h ≃ (E p h →₀ ℤ)).trans
        Finsupp.equivFunOnFinite
      map_add' := by
        intro a b
        rfl }
  let L : R p h ≃ₗ[ℤ] (E p h → ℤ) :=
    { toFun := T
      invFun := T.symm
      left_inv := T.symm_apply_apply
      right_inv := T.apply_symm_apply
      map_add' := fun a b => map_add T a b
      map_smul' := by
        intro z a
        change T (z • a) = z • T a
        rw [map_zsmul] }
  refine ⟨L, ?_⟩
  intro g
  funext k
  change (Finsupp.single g (1 : ℤ)) k =
    (Pi.single g (1 : ℤ) : E p h → ℤ) k
  by_cases hk : k = g
  · subst k
    simp
  · simp [Finsupp.single_apply, Pi.single_apply, hk, Ne.symm hk]

private lemma encode_bijective (hp : p.Prime) :
    Function.Bijective (encode p h) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨L, hL⟩ := integral_coordinates (h := h) hp
  have hsur : Function.Surjective (encode p h) := by
    intro a
    have he : a = ∑ g : E p h, L a g • MonoidAlgebra.of ℤ (E p h) g := by
      apply L.injective
      rw [map_sum]
      funext g
      rw [Finset.sum_apply, Finset.sum_eq_single g]
      · rw [map_smul, hL, Pi.smul_apply]
        simp
      · intro g' _ hg'
        rw [map_smul, hL, Pi.smul_apply]
        simp [Pi.single_apply, hg', Ne.symm hg']
      · simp
    have ha : a ∈ high p h 0 := by
      rw [he]
      apply Submodule.sum_mem
      intro g _
      exact (high p h 0).smul_mem _ (group_high hp g)
    obtain ⟨c, _, hc⟩ := ha
    exact ⟨c, hc.symm⟩
  have hc : Fintype.card (Exponents p h) = Fintype.card (E p h) := by
    rw [Fintype.card_congr
      (Multiplicative.toAdd : E p h ≃ (Fin h → ZMod p))]
    simp [Exponents, ZMod.card]
  let σ : Exponents p h ≃ E p h := Fintype.equivOfCardEq hc
  let T : (Exponents p h → ℤ) →ₗ[ℤ] (Exponents p h → ℤ) :=
    { toFun := fun c e => L (encode p h c) (σ e)
      map_add' := by
        intro c d
        funext e
        simp
      map_smul' := by
        intro z c
        funext e
        change L (encode p h (z • c)) (σ e) =
          z • L (encode p h c) (σ e)
        rw [map_smul, map_smul, Pi.smul_apply] }
  have hT : Function.Surjective T := by
    intro c
    obtain ⟨a, ha⟩ := L.surjective (fun g => c (σ.symm g))
    obtain ⟨d, hd⟩ := hsur a
    refine ⟨d, ?_⟩
    funext e
    change L (encode p h d) (σ e) = c e
    simp [hd, ha]
  have hi : Function.Injective T :=
    IsNoetherian.injective_of_surjective_endomorphism T hT
  refine ⟨?_, hsur⟩
  intro a b hab
  apply hi
  funext e
  change L (encode p h a) (σ e) = L (encode p h b) (σ e)
  rw [hab]

private lemma cancel_p_ring (hp : p.Prime) {a b : R p h}
    (hab : p • a = p • b) : a = b := by
  obtain ⟨ha, hs⟩ := encode_bijective (h := h) hp
  obtain ⟨c, rfl⟩ := hs a
  obtain ⟨d, rfl⟩ := hs b
  have he : p • c = p • d := by
    apply ha
    simpa only [map_nsmul] using hab
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcd : c = d := by
    funext e
    have ht := congrFun he e
    simp only [Pi.smul_apply, nsmul_eq_mul] at ht
    exact mul_left_cancel₀ hp' ht
  rw [hcd]

private lemma cancel_p_cochain (hp : p.Prime) {a b : C p h m}
    (hab : p • a = p • b) : a = b := by
  funext i
  exact cancel_p_ring hp (congrFun hab i)

private lemma high_saturated (hp : p.Prime) (d : ℕ) (a : R p h)
    (ha : p • a ∈ high p h d) : a ∈ high p h d := by
  obtain ⟨hi, hs⟩ := encode_bijective (h := h) hp
  obtain ⟨c, rfl⟩ := hs a
  obtain ⟨b, hb, he⟩ := ha
  have hc : p • c = b := by
    apply hi
    rw [map_nsmul, he]
  refine ⟨c, ?_, rfl⟩
  intro e he'
  have ht := congrFun hc e
  rw [hb e he'] at ht
  simp only [Pi.smul_apply, nsmul_eq_mul] at ht
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact (mul_eq_zero.mp ht).resolve_left hp'

private lemma coefficient_dvd (hp : p.Prime) (c : Exponents p h → ℤ)
    (hc : (p : R p h) ∣ encode p h c) (e : Exponents p h) :
    (p : ℤ) ∣ c e := by
  obtain ⟨b, hb⟩ := hc
  obtain ⟨d, rfl⟩ := (encode_bijective (h := h) hp).2 b
  have he : c = p • d := by
    apply (encode_bijective (h := h) hp).1
    rw [map_nsmul, hb, nsmul_eq_mul]
  rw [he]
  exact ⟨d e, by simp [nsmul_eq_mul]⟩

private lemma single_coefficient_dvd (hp : p.Prime) (e : Exponents p h)
    (z : ℤ) (hz : (p : R p h) ∣ z • monomial p h e) :
    (p : ℤ) ∣ z := by
  classical
  rw [← encode_single] at hz
  simpa using coefficient_dvd hp _ hz e

private lemma monomial_not_dvd (hp : p.Prime) (e : Exponents p h) :
    ¬ (p : R p h) ∣ monomial p h e := by
  intro hd
  have ht := single_coefficient_dvd hp e 1 (by simpa using hd)
  have hn : p ∣ 1 := by exact_mod_cast ht
  exact hp.not_dvd_one hn

private lemma X_order (hp : p.Prime) (i : Fin h) :
    (X p i + 1) ^ p = 1 := by
  have hg :
      (Multiplicative.ofAdd (Pi.single i (1 : ZMod p)) : E p h) ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd
      ((Multiplicative.ofAdd (Pi.single i (1 : ZMod p)) : E p h) ^ p) = 0
    rw [toAdd_pow]
    funext j
    simp [nsmul_eq_mul, ZMod.natCast_self]
  unfold X
  rw [sub_add_cancel, ← map_pow, hg, map_one]

private lemma X_reduction (hp : p.Prime) (i : Fin h) :
    ∃ q : R p h, X p i ^ p =
      (p : R p h) * (X p i * (-1 + X p i * q)) := by
  let x := X p i
  let F : ℕ → R p h := fun j => x ^ j * ↑(p.choose j)
  have hp2 := hp.two_le
  have hsum : (∑ j ∈ Finset.range (p + 1), F j) = 1 := by
    have ht := X_order hp i
    rw [add_pow] at ht
    simpa [F, x] using ht
  have hsplit := Finset.sum_range_succ' F (p - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hsplit
  have hsplit' := Finset.sum_range_succ' (fun j => F (j + 1)) (p - 2)
  rw [show p - 2 + 1 = p - 1 by omega] at hsplit'
  have hd : (p : R p h) * x ^ 2 ∣
      ∑ j ∈ Finset.range (p - 2), F (j + 1 + 1) := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hc : p ∣ p.choose (j + 1 + 1) :=
      hp.dvd_choose_self (by omega) (by omega)
    obtain ⟨k, hk⟩ := hc
    refine ⟨x ^ j * (k : R p h), ?_⟩
    unfold F
    rw [hk, Nat.cast_mul, show j + 1 + 1 = j + 2 by omega, pow_add]
    ring
  obtain ⟨q, hq⟩ := hd
  rw [Finset.sum_range_succ, hsplit, hsplit', hq] at hsum
  have h0 : F 0 = 1 := by simp [F]
  have h1 : F (0 + 1) = x * (p : R p h) := by simp [F]
  have hlast : F p = x ^ p := by simp [F]
  rw [h0, h1, hlast] at hsum
  refine ⟨-q, ?_⟩
  change x ^ p = (p : R p h) * (x * (-1 + x * -q))
  linear_combination hsum

private lemma X_dvd (hp : p.Prime) (i : Fin h) :
    (p : R p h) ∣ X p i ^ p := by
  obtain ⟨q, hq⟩ := X_reduction hp i
  exact ⟨_, hq⟩

private lemma overflow_dvd (hp : p.Prime) (f : Fin h → ℕ)
    (hf : ∃ i, p ≤ f i) : (p : R p h) ∣ powers p f := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨g, _, _, hg⟩ := powers_split (p := p) f i p hi
  rw [hg]
  exact dvd_mul_of_dvd_left (X_dvd hp i) _

private lemma excessive_total_dvd (hp : p.Prime) (f : Fin h → ℕ)
    (hf : h * (p - 1) < total f) :
    (p : R p h) ∣ powers p f := by
  apply overflow_dvd hp
  by_contra! hn
  have ht : total f ≤ h * (p - 1) := by
    rw [← total_const]
    apply Finset.sum_le_sum
    intro i _
    have := hn i
    omega
  omega

private def testIdeal (I : Ideal (R p h)) (a : R p h) : Ideal (R p h) where
  carrier := {b | b * a ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc
    change (b + c) * a ∈ I
    rw [add_mul]
    exact I.add_mem hb hc
  smul_mem' := by
    intro b c hc
    change (b * c) * a ∈ I
    rw [mul_assoc]
    exact I.mul_mem_left b hc

private lemma augmentation_le (hp : p.Prime) (I : Ideal (R p h))
    (hi : ∀ i : Fin h, X p i ∈ I) : augmentation p h ≤ I := by
  apply Ideal.span_le.mpr
  rintro _ ⟨g, rfl⟩
  obtain ⟨e, he⟩ := group_word hp g
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have hx (i : Fin h) : Ideal.Quotient.mk I (X p i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hi i)
  change Ideal.Quotient.mk I (MonoidAlgebra.of ℤ (E p h) g - 1) = 0
  rw [he, map_sub, map_prod, map_one]
  simp [map_pow, map_add, hx]

private def W (p h s : ℕ) : Ideal (R p h) where
  carrier := {a | ∀ b ∈ augmentation p h ^ (s + 1),
    (p : R p h) ∣ b * a}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb c hc
    rw [mul_add]
    exact dvd_add (ha c hc) (hb c hc)
  smul_mem' := by
    intro a b hb c hc
    change (p : R p h) ∣ c * (a * b)
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right (hb c hc) a

private lemma mem_W_iff (a : R p h) (s : ℕ) :
    a ∈ W p h s ↔ ∀ b ∈ augmentation p h ^ (s + 1),
      (p : R p h) ∣ b * a := Iff.rfl

private lemma weight_iff_W (s : ℕ) (u : C p h m) :
    weightLE s u ↔ ∀ j, u j ∈ W p h s := by
  constructor
  · intro hu j b hb
    obtain ⟨a, ha⟩ := hu j b hb
    exact ⟨a, by rw [ha, nsmul_eq_mul]⟩
  · intro hu j b hb
    obtain ⟨a, ha⟩ := hu j b hb
    exact ⟨a, by rw [ha, nsmul_eq_mul]⟩

private lemma W_mono {s t : ℕ} (hst : s ≤ t) :
    W p h s ≤ W p h t := by
  intro a ha b hb
  exact ha b (Ideal.pow_le_pow_right (Nat.add_le_add_right hst 1) hb)

private lemma W_of_dvd (s : ℕ) {a : R p h} (ha : (p : R p h) ∣ a) :
    a ∈ W p h s := by
  intro b _
  exact dvd_mul_of_dvd_right ha b

private lemma nsmul_mem_W (s : ℕ) (a : R p h) :
    p • a ∈ W p h s := by
  apply W_of_dvd
  rw [nsmul_eq_mul]
  exact dvd_mul_right _ _

private lemma powers_annihilated (hp : p.Prime) (k : ℕ) (f : Fin h → ℕ)
    (hd : h * (p - 1) < k + total f) :
    augmentation p h ^ k ≤
      testIdeal (Ideal.span ({(p : R p h)} : Set (R p h))) (powers p f) := by
  classical
  let I := Ideal.span ({(p : R p h)} : Set (R p h))
  induction k generalizing f with
  | zero =>
    intro a _
    change a * powers p f ∈ I
    apply I.mul_mem_left
    apply Ideal.mem_span_singleton.mpr
    exact excessive_total_dvd hp f (by omega)
  | succ k ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    have htest : augmentation p h ≤ testIdeal I (a * powers p f) := by
      apply augmentation_le hp
      intro i
      have ht := ih (Pi.single i 1 + f) (by
        rw [total_add, total_single]
        omega)
      have hm := ht ha
      change a * powers p (Pi.single i 1 + f) ∈ I at hm
      rw [powers_add, powers_single, pow_one] at hm
      change X p i * (a * powers p f) ∈ I
      rwa [mul_left_comm]
    have hm := htest hb
    change b * (a * powers p f) ∈ I at hm
    change (a * b) * powers p f ∈ I
    rwa [mul_comm a b, mul_assoc]

private lemma powers_W (hp : p.Prime) (s : ℕ) (f : Fin h → ℕ)
    (hd : h * (p - 1) - s ≤ total f) :
    powers p f ∈ W p h s := by
  intro b hb
  apply Ideal.mem_span_singleton.mp
  exact powers_annihilated hp (s + 1) f (by omega) hb

private lemma monomial_W (hp : p.Prime) (s : ℕ) (e : Exponents p h)
    (hd : h * (p - 1) - s ≤ degree e) :
    monomial p h e ∈ W p h s := by
  rw [monomial_eq]
  exact powers_W hp s _ hd

private lemma high_le_W (hp : p.Prime) (s : ℕ) :
    ∀ a ∈ high p h (h * (p - 1) - s), a ∈ W p h s := by
  rintro a ⟨c, hc, rfl⟩
  rw [encode_apply]
  apply Submodule.sum_mem
  intro e _
  by_cases he : degree e < h * (p - 1) - s
  · simp [hc e he]
  · rw [zsmul_eq_mul]
    exact (W p h s).mul_mem_left _ (monomial_W hp s e (by omega))

private lemma complement_overflow (hp : p.Prime) (e f : Exponents p h)
    (he : degree e ≤ degree f) (hne : f ≠ e) :
    (p : R p h) ∣ powers p (complement e) * monomial p h f := by
  classical
  rw [monomial_eq, ← powers_add]
  apply overflow_dvd hp
  have hex : ∃ i, (e i).val < (f i).val := by
    by_contra! hn
    have hex' : ∃ i, (f i).val < (e i).val := by
      by_contra! hn'
      apply hne
      funext i
      exact Fin.ext (le_antisymm (hn i) (hn' i))
    obtain ⟨i, hi⟩ := hex'
    have hlt : degree f < degree e := by
      apply Finset.sum_lt_sum
      · exact fun j _ => hn j
      · exact ⟨i, Finset.mem_univ i, hi⟩
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  change p ≤ p - 1 - (e i).val + (f i).val
  have := (e i).isLt
  omega

private lemma int_smul_dvd (a : R p h) (z : ℤ)
    (hz : (p : ℤ) ∣ z) : (p : R p h) ∣ z • a := by
  obtain ⟨k, rfl⟩ := hz
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
  exact dvd_mul_right _ _

private lemma low_coefficients (hp : p.Prime) (s : ℕ)
    (c : Exponents p h → ℤ) (hc : encode p h c ∈ W p h s) :
    ∀ e, degree e < h * (p - 1) - s → (p : ℤ) ∣ c e := by
  classical
  suffices ∀ d : ℕ, ∀ e : Exponents p h, degree e < d →
      degree e < h * (p - 1) - s → (p : ℤ) ∣ c e by
    intro e he
    exact this (degree e + 1) e (by omega) he
  intro d
  induction d with
  | zero =>
    intro e he
    omega
  | succ d ih =>
    intro e hed he
    let b := powers p (complement e)
    have hdeg := total_complement e
    have hb : b ∈ augmentation p h ^ (s + 1) := by
      apply Ideal.pow_le_pow_right
        (show s + 1 ≤ total (complement e) by omega)
      exact powers_mem _
    have ht := hc b hb
    rw [encode_apply, Finset.mul_sum] at ht
    let F : Exponents p h → R p h :=
      fun f => b * (c f • monomial p h f)
    have hrest : (p : R p h) ∣
        ∑ f ∈ Finset.univ.erase e, F f := by
      apply Finset.dvd_sum
      intro f hf
      have hne := (Finset.mem_erase.mp hf).1
      by_cases hfe : degree f < degree e
      · exact dvd_mul_of_dvd_right
          (int_smul_dvd _ _ (ih f (by omega) (by omega))) _
      · unfold F
        rw [mul_smul_comm]
        rw [zsmul_eq_mul]
        exact dvd_mul_of_dvd_right
          (complement_overflow hp e f (by omega) hne) _
    have hall : (p : R p h) ∣ ∑ f, F f := ht
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)] at hall
    have hterm : (p : R p h) ∣ F e := by
      have hd := dvd_sub hall hrest
      simpa using hd
    unfold F b at hterm
    rw [mul_smul_comm, complementary_product hp e] at hterm
    exact single_coefficient_dvd hp _ _ hterm

private lemma W_decomposition (hp : p.Prime) (s : ℕ) (a : R p h) :
    a ∈ W p h s ↔
      ∃ b ∈ high p h (h * (p - 1) - s), ∃ z : R p h, a = b + p • z := by
  classical
  constructor
  · intro ha
    obtain ⟨c, rfl⟩ := (encode_bijective (h := h) hp).2 a
    let d : Exponents p h → ℤ :=
      fun e => if degree e < h * (p - 1) - s then 0 else c e
    have hd : encode p h d ∈ high p h (h * (p - 1) - s) := by
      exact ⟨d, fun e he => by simp [d, he], rfl⟩
    have hdiv : (p : R p h) ∣ encode p h c - encode p h d := by
      rw [← map_sub, encode_apply]
      apply Finset.dvd_sum
      intro e _
      apply int_smul_dvd
      by_cases he : degree e < h * (p - 1) - s
      · simpa [d, he] using low_coefficients hp s c ha e he
      · simp [d, he]
    obtain ⟨z, hz⟩ := hdiv
    refine ⟨_, hd, z, ?_⟩
    rw [nsmul_eq_mul, ← hz]
    abel
  · rintro ⟨b, hb, z, rfl⟩
    exact (W p h s).add_mem (high_le_W hp s b hb) (nsmul_mem_W s z)

theorem weightLE_iff_monomials (hp : p.Prime) (s : ℕ) (u : C p h m) :
    weightLE s u ↔
      ∃ c : Fin m → Exponents p h → ℤ,
        (∀ j e, c j e ≠ 0 → h * (p - 1) - s ≤ degree e) ∧
        ∃ a : C p h m,
          u = (fun j => ∑ e, c j e • monomial p h e) + p • a := by
  classical
  rw [weight_iff_W]
  constructor
  · intro hu
    have hex : ∀ j, ∃ c : Exponents p h → ℤ,
        (∀ e, degree e < h * (p - 1) - s → c e = 0) ∧
        ∃ z : R p h, u j = encode p h c + p • z := by
      intro j
      obtain ⟨b, ⟨c, hc, rfl⟩, z, hz⟩ :=
        (W_decomposition hp s (u j)).mp (hu j)
      exact ⟨c, hc, z, hz⟩
    choose c hc using hex
    have hz : ∀ j, ∃ z : R p h, u j = encode p h (c j) + p • z :=
      fun j => (hc j).2
    choose a ha using hz
    refine ⟨c, ?_, a, ?_⟩
    · intro j e he
      by_contra! hlt
      exact he ((hc j).1 e hlt)
    · funext j
      exact ha j
  · rintro ⟨c, hc, a, rfl⟩ j
    apply (W_decomposition hp s _).mpr
    refine ⟨encode p h (c j), ?_, a j, rfl⟩
    refine ⟨c j, ?_, rfl⟩
    intro e he
    by_contra hne
    have := hc j e hne
    omega

private lemma weight_mono {s t : ℕ} (hst : s ≤ t) {u : C p h m}
    (hu : weightLE s u) : weightLE t u := by
  rw [weight_iff_W] at hu ⊢
  exact fun j => W_mono hst (hu j)

private lemma weight_add {s : ℕ} {u v : C p h m}
    (hu : weightLE s u) (hv : weightLE s v) : weightLE s (u + v) := by
  rw [weight_iff_W] at hu hv ⊢
  exact fun j => (W p h s).add_mem (hu j) (hv j)

private lemma weight_sub {s : ℕ} {u v : C p h m}
    (hu : weightLE s u) (hv : weightLE s v) : weightLE s (u - v) := by
  rw [weight_iff_W] at hu hv ⊢
  exact fun j => (W p h s).sub_mem (hu j) (hv j)

private lemma weight_p (s : ℕ) (u : C p h m) : weightLE s (p • u) := by
  rw [weight_iff_W]
  exact fun j => nsmul_mem_W s (u j)

private lemma weight_zero (s : ℕ) : weightLE s (0 : C p h m) := by
  rw [weight_iff_W]
  exact fun _ => (W p h s).zero_mem

private lemma weight_add_p_iff (s : ℕ) (u a : C p h m) :
    weightLE s (u + p • a) ↔ weightLE s u := by
  constructor
  · intro hu
    simpa using weight_sub hu (weight_p s a)
  · intro hu
    exact weight_add hu (weight_p s a)

private lemma monomial_weight_exact (hp : p.Prime) (s : ℕ)
    (e : Exponents p h) (he : degree e + s = h * (p - 1))
    (t : ℕ) (ht : monomial p h e ∈ W p h t) : s ≤ t := by
  classical
  by_contra! hlt
  have hc : encode p h (Pi.single e 1) ∈ W p h t := by
    simpa [encode_single] using ht
  have hd := low_coefficients hp t _ hc e (by omega)
  have hd' : (p : ℤ) ∣ 1 := by simpa using hd
  have hn : p ∣ 1 := by exact_mod_cast hd'
  exact hp.not_dvd_one hn

private def lifted (p h d t : ℕ) : Submodule ℤ (R p h) where
  carrier := {a | ∃ b ∈ high p h d, ∃ z ∈ W p h t, a = b + p • z}
  zero_mem' := by
    exact ⟨0, (high p h d).zero_mem, 0, (W p h t).zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨a', ha, z, hz, rfl⟩ ⟨b', hb, w, hw, rfl⟩
    refine ⟨a' + b', (high p h d).add_mem ha hb,
      z + w, (W p h t).add_mem hz hw, ?_⟩
    rw [smul_add]
    abel
  smul_mem' := by
    rintro k a ⟨b, hb, z, hz, rfl⟩
    refine ⟨k • b, (high p h d).smul_mem k hb, k • z, ?_, ?_⟩
    · rw [zsmul_eq_mul]
      exact (W p h t).mul_mem_left _ hz
    · rw [smul_add, smul_comm k p z]

private lemma high_lifted (d t : ℕ) {a : R p h} (ha : a ∈ high p h d) :
    a ∈ lifted p h d t := by
  exact ⟨a, ha, 0, (W p h t).zero_mem, by simp⟩

private lemma p_lifted (d t : ℕ) {a : R p h} (ha : a ∈ W p h t) :
    p • a ∈ lifted p h d t := by
  exact ⟨0, (high p h d).zero_mem, a, ha, by simp⟩

private lemma divide_lifted (hp : p.Prime) (s t : ℕ) (hst : s ≤ t)
    (a : R p h) (ha : p • a ∈ lifted p h (h * (p - 1) - s) t) :
    a ∈ W p h t := by
  obtain ⟨b, hb, z, hz, he⟩ := ha
  have hdiff : p • (a - z) ∈ high p h (h * (p - 1) - s) := by
    rw [smul_sub, he, add_sub_cancel_right]
    exact hb
  have h' := high_saturated hp _ _ hdiff
  have hw : a - z ∈ W p h t := W_mono hst (high_le_W hp s _ h')
  simpa using (W p h t).add_mem hw hz

private lemma betaBound_ge (hp : p.Prime) (s : ℕ)
    (hs : s ≤ h * (p - 1)) : s ≤ betaBound p h s := by
  have hp2 := hp.two_le
  unfold betaBound
  dsimp
  split_ifs <;> omega

private lemma betaBound_zero (p h : ℕ) : betaBound p h 0 = 0 := by
  simp [betaBound]

private lemma reduction_degree (hp : p.Prime) (s : ℕ)
    (hs : s ≤ h * (p - 1)) (hs0 : 0 < s) (d : ℕ)
    (hd : h * (p - 1) - s + 1 ≤ p + d) :
    h * (p - 1) - betaBound p h s ≤ 1 + d := by
  have hp2 := hp.two_le
  unfold betaBound
  dsimp
  split_ifs <;> omega

private lemma positive_matrix_degree (e f : Exponents p h)
    (i : Fin h) (hi : p ≤ (values e + values f) i) :
    1 ≤ degree f := by
  have hle : (f i).val ≤ degree f := by
    exact Finset.single_le_sum (f := fun j => (f j).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have he := (e i).isLt
  change p ≤ (e i).val + (f i).val at hi
  omega

private lemma monomial_product_lifted (hp : p.Prime) (s : ℕ)
    (hs : s ≤ h * (p - 1)) (hs0 : 0 < s)
    (e f : Exponents p h) (he : h * (p - 1) - s ≤ degree e) :
    monomial p h f * monomial p h e ∈
      lifted p h (h * (p - 1) - s) (betaBound p h s) := by
  classical
  rw [mul_comm (monomial p h f) (monomial p h e),
    monomial_eq, monomial_eq, ← powers_add]
  by_cases hb : ∀ i, (values e + values f) i < p
  · apply high_lifted
    apply powers_high _ _ hb
    rw [total_add, ← degree_eq, ← degree_eq]
    omega
  · push_neg at hb
    obtain ⟨i, hi⟩ := hb
    have hf := positive_matrix_degree e f i hi
    obtain ⟨g, _, hg, hprod⟩ :=
      powers_split (p := p) (values e + values f) i p hi
    rw [total_add, ← degree_eq, ← degree_eq] at hg
    obtain ⟨q, hq⟩ := X_reduction hp i
    have hd := reduction_degree hp s hs hs0 (total g) (by omega)
    have hw : X p i * powers p g ∈ W p h (betaBound p h s) := by
      have ht := powers_W hp (betaBound p h s) (Pi.single i 1 + g)
        (by rw [total_add, total_single]; exact hd)
      rwa [powers_add, powers_single, pow_one] at ht
    have hw' := (W p h (betaBound p h s)).mul_mem_left
      (-1 + X p i * q) hw
    rw [hprod, hq]
    convert p_lifted (h * (p - 1) - s) (betaBound p h s) hw' using 1
    rw [nsmul_eq_mul]
    ring

private lemma ring_times_high_lifted (hp : p.Prime) (s : ℕ)
    (hs : s ≤ h * (p - 1)) (hs0 : 0 < s)
    (a b : R p h) (hb : b ∈ high p h (h * (p - 1) - s)) :
    a * b ∈ lifted p h (h * (p - 1) - s) (betaBound p h s) := by
  classical
  obtain ⟨c, hc, rfl⟩ := hb
  obtain ⟨d, rfl⟩ := (encode_bijective (h := h) hp).2 a
  rw [encode_apply, encode_apply, Finset.sum_mul]
  apply Submodule.sum_mem
  intro f _
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  intro e _
  by_cases he : degree e < h * (p - 1) - s
  · simp [hc e he]
  · rw [smul_mul_assoc, mul_smul_comm]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact monomial_product_lifted hp s hs hs0 e f (by omega)

private lemma positive_lift (hp : p.Prime) (s : ℕ)
    (hs : s ≤ h * (p - 1)) (hs0 : 0 < s)
    (u : C p h m) (hu : weightLE s u) :
    ∃ a : C p h m, ∀ (r : ℕ) (D : Matrix (Fin r) (Fin m) (R p h))
      (v : C p h r), D.mulVec (u + p • a) = p • v →
        weightLE (betaBound p h s) v := by
  classical
  obtain ⟨c, hc, b, hb⟩ := (weightLE_iff_monomials hp s u).mp hu
  refine ⟨-b, ?_⟩
  have he : u + p • (-b) = fun j => encode p h (c j) := by
    rw [hb, smul_neg, add_neg_cancel_right]
    rfl
  have hh : ∀ j, encode p h (c j) ∈ high p h (h * (p - 1) - s) := by
    intro j
    refine ⟨c j, ?_, rfl⟩
    intro e hlt
    by_contra hne
    have := hc j e hne
    omega
  intro r D v hv
  rw [he] at hv
  rw [weight_iff_W]
  intro j
  apply divide_lifted hp s _ (betaBound_ge hp s hs)
  have hj := congrFun hv j
  rw [Pi.smul_apply] at hj
  rw [← hj]
  change (∑ k, D j k * encode p h (c k)) ∈
    lifted p h (h * (p - 1) - s) (betaBound p h s)
  apply Submodule.sum_mem
  intro k _
  exact ring_times_high_lifted hp s hs hs0 _ _ (hh k)

private lemma invariant_factor (hp : p.Prime) (i : Fin h) :
    ∃ a : R p h, X p i * a = 0 ∧
      (p : R p h) ∣ a - X p i ^ (p - 1) := by
  obtain ⟨q, hq⟩ := X_reduction hp i
  let z := -1 + X p i * q
  refine ⟨X p i ^ (p - 1) - (p : R p h) * z, ?_, ?_⟩
  · have he : X p i * X p i ^ (p - 1) = X p i ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    rw [mul_sub, he, hq]
    unfold z
    ring
  · refine ⟨-z, ?_⟩
    ring

private lemma prod_congr_dvd {ι : Type*} (S : Finset ι)
    (a b : ι → R p h) (hab : ∀ i ∈ S, (p : R p h) ∣ a i - b i) :
    (p : R p h) ∣ (∏ i ∈ S, a i) - ∏ i ∈ S, b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have h1 := hab i (Finset.mem_insert_self i S)
    have h2 := ih (fun j hj => hab j (Finset.mem_insert_of_mem hj))
    have ht := dvd_add
      (dvd_mul_of_dvd_left h1 (∏ j ∈ S, a j))
      (dvd_mul_of_dvd_right h2 (b i))
    convert ht using 1
    ring

private lemma invariant_top (hp : p.Prime) :
    ∃ a : R p h, (∀ b ∈ augmentation p h, b * a = 0) ∧
      (p : R p h) ∣ a - monomial p h (topExp hp h) := by
  classical
  choose a ha using (fun i : Fin h => invariant_factor hp i)
  refine ⟨∏ i, a i, ?_, ?_⟩
  · have hj : augmentation p h ≤
        testIdeal (⊥ : Ideal (R p h)) (∏ i, a i) := by
      apply augmentation_le hp
      intro i
      change X p i * (∏ j, a j) ∈ (⊥ : Ideal (R p h))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← mul_assoc, (ha i).1, zero_mul]
      exact Submodule.zero_mem _
    intro b hb
    exact hj hb
  · rw [monomial_eq, top_values]
    exact prod_congr_dvd Finset.univ a (fun i => X p i ^ (p - 1))
      (fun i _ => (ha i).2)

private lemma high_top_single (hp : p.Prime) (a : R p h)
    (ha : a ∈ high p h (h * (p - 1))) :
    ∃ k : ℤ, a = k • monomial p h (topExp hp h) := by
  classical
  obtain ⟨c, hc, rfl⟩ := ha
  refine ⟨c (topExp hp h), ?_⟩
  rw [encode_apply, Finset.sum_eq_single (topExp hp h)]
  · intro e _ hne
    have hlt : degree e < h * (p - 1) := by
      by_contra! hge
      exact hne (eq_top_of_degree hp e hge)
    simp [hc e hlt]
  · simp

private lemma invariant_correction (hp : p.Prime) (a : R p h)
    (ha : a ∈ W p h 0) :
    ∃ z : R p h, ∀ b ∈ augmentation p h, b * (a + p • z) = 0 := by
  obtain ⟨c, hc, w, hw⟩ := (W_decomposition hp 0 a).mp ha
  rw [Nat.sub_zero] at hc
  obtain ⟨k, hk⟩ := high_top_single hp c hc
  obtain ⟨y, hy, q, hq⟩ := invariant_top (h := h) hp
  refine ⟨k • q - w, ?_⟩
  have he : a + p • (k • q - w) = k • y := by
    have hq' : p • q = y - monomial p h (topExp hp h) := by
      rw [nsmul_eq_mul, hq]
    rw [hw, hk, smul_sub, smul_comm p k q, hq', smul_sub]
    abel
  intro b hb
  rw [he, mul_smul_comm, hy b hb, smul_zero]

private lemma zero_lift (hp : p.Prime) (u : C p h m) (hu : weightLE 0 u) :
    ∃ a : C p h m, ∀ (r : ℕ) (D : Matrix (Fin r) (Fin m) (R p h))
      (v : C p h r), D.mulVec (u + p • a) = p • v → weightLE 0 v := by
  classical
  rw [weight_iff_W] at hu
  choose a ha using (fun j => invariant_correction hp (u j) (hu j))
  refine ⟨a, ?_⟩
  intro r D v hv j b hb
  rw [show 0 + 1 = 1 by rfl, pow_one] at hb
  have hz : b * (D.mulVec (u + p • a)) j = 0 := by
    change b * (∑ k, D j k * (u k + p • a k)) = 0
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [mul_left_comm, ha k b hb, mul_zero]
  rw [hv, Pi.smul_apply, mul_smul_comm] at hz
  have hz' : b * v j = 0 := by
    apply cancel_p_ring hp
    simpa using hz
  exact ⟨0, by simp [hz']⟩

theorem exists_beta_lift (hp : p.Prime) (ho : Odd p) (hh : 0 < h)
    (s : ℕ) (hs : s ≤ h * (p - 1)) (u : C p h m) (hu : weightLE s u) :
    ∃ a : C p h m, ∀ (r : ℕ) (D : Matrix (Fin r) (Fin m) (R p h))
      (v : C p h r), D.mulVec (u + p • a) = p • v →
        weightLE (betaBound p h s) v := by
  by_cases hs0 : s = 0
  · subst s
    rw [betaBound_zero]
    exact zero_lift hp u hu
  · exact positive_lift hp s hs (Nat.pos_of_ne_zero hs0) u hu

private lemma divided_change (hp : p.Prime)
    (D : Matrix (Fin n) (Fin m) (R p h))
    (u a : C p h m) (v z : C p h n)
    (hu : D.mulVec u = p • v)
    (hz : D.mulVec (u + p • a) = p • z) :
    z = v + D.mulVec a := by
  apply cancel_p_cochain hp
  rw [← hz, Matrix.mulVec_add, hu, Matrix.mulVec_smul, smul_add]

theorem beta_filtered (hp : p.Prime) (ho : Odd p) (hh : 0 < h)
    (s : ℕ) (hs : s ≤ h * (p - 1))
    (A : Matrix (Fin m) (Fin l) (R p h))
    (D : Matrix (Fin n) (Fin m) (R p h)) (hDA : D * A = 0)
    (u : C p h m) (v : C p h n) (hu : filtered A s u)
    (hd : D.mulVec u = p • v) :
    filtered D (betaBound p h s) v := by
  obtain ⟨b, hb⟩ := hu
  obtain ⟨a, ha⟩ := exists_beta_lift hp ho hh s hs _ hb
  have hd' : D.mulVec (u - A.mulVec b + p • a) =
      p • (v + D.mulVec a) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hDA, Matrix.zero_mulVec, sub_zero, hd, Matrix.mulVec_smul, smul_add]
  refine ⟨-a, ?_⟩
  rw [Matrix.mulVec_neg, sub_neg_eq_add]
  exact ha n D _ hd'

private lemma filtered_mono {s t : ℕ} (hst : s ≤ t)
    (D : Matrix (Fin n) (Fin m) (R p h)) (v : C p h n)
    (hv : filtered D s v) : filtered D t v := by
  obtain ⟨a, ha⟩ := hv
  exact ⟨a, weight_mono hst ha⟩

private lemma filtered_add_boundary_iff
    (D : Matrix (Fin n) (Fin m) (R p h)) (t : ℕ)
    (v : C p h n) (a : C p h m) :
    filtered D t (v + D.mulVec a) ↔ filtered D t v := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [Matrix.mulVec_sub]
    convert hb using 1
    abel
  · rintro ⟨b, hb⟩
    refine ⟨b + a, ?_⟩
    rw [Matrix.mulVec_add]
    convert hb using 1
    abel

private lemma beta_no_incoming (hp : p.Prime) (ho : Odd p) (hh : 0 < h)
    (s : ℕ) (hs : s ≤ h * (p - 1))
    (D : Matrix (Fin n) (Fin m) (R p h))
    (u : C p h m) (v : C p h n) (hu : weightLE s u)
    (hd : D.mulVec u = p • v) :
    filtered D (betaBound p h s) v := by
  apply beta_filtered hp ho hh s hs
    (0 : Matrix (Fin m) (Fin m) (R p h)) D (by simp) u v _ hd
  exact ⟨0, by simpa using hu⟩

private def block (a b c : R p h) : Matrix (Fin 3) (Fin 3) (R p h) :=
  !![a, 0, 0; b, c, 0; 0, 0, 0]

private lemma block_apply (a b c : R p h) (u : C p h 3) :
    (block a b c).mulVec u =
      ![a * u 0, b * u 0 + c * u 1, 0] := by
  funext i
  fin_cases i <;> simp [block, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma vector_weight (s : ℕ) (a b c : R p h)
    (ha : a ∈ W p h s) (hb : b ∈ W p h s) (hc : c ∈ W p h s) :
    weightLE s ![a, b, c] := by
  rw [weight_iff_W]
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private def SharpData (p h s : ℕ) : Prop :=
  ∃ (D : Matrix (Fin 3) (Fin 3) (R p h)) (u v : C p h 3),
    weightLE s u ∧ D.mulVec u = p • v ∧
    (∀ t, weightLE t u → s ≤ t) ∧
    (∀ t, filtered D t v → betaBound p h s ≤ t)

private lemma sharp_block (hp : p.Prime) (s : ℕ)
    (hs : s ≤ h * (p - 1)) (a b c u w z : R p h)
    (hu : u ∈ W p h s) (hw : w ∈ W p h s)
    (h1 : a * u = p • z) (h2 : b * u + c * w = 0)
    (hlower : ∀ (t : ℕ) (A B : R p h),
      z - a * A ∈ W p h t →
      0 - (b * A + c * B) ∈ W p h t →
      betaBound p h s ≤ t) :
    SharpData p h s := by
  obtain ⟨e, he⟩ := exists_degree (h := h) hp (h * (p - 1) - s)
    (Nat.sub_le _ _)
  let v : C p h 3 := ![u, w, monomial p h e]
  let y : C p h 3 := ![z, 0, 0]
  refine ⟨block a b c, v, y, ?_, ?_, ?_, ?_⟩
  · exact vector_weight s _ _ _ hu hw (monomial_W hp s e (by omega))
  · rw [block_apply]
    funext i
    fin_cases i <;> simp [v, y, h1, h2]
  · intro t ht
    rw [weight_iff_W] at ht
    exact monomial_weight_exact hp s e (by omega) t (ht 2)
  · rintro t ⟨q, hq⟩
    rw [block_apply, weight_iff_W] at hq
    exact hlower t (q 0) (q 1) (hq 0) (hq 1)

private lemma sharp_zero (hp : p.Prime) (h : ℕ) : SharpData p h 0 := by
  apply sharp_block hp 0 (Nat.zero_le _) 0 0 0 0 0 0
  · exact (W p h 0).zero_mem
  · exact (W p h 0).zero_mem
  · simp
  · simp
  · intro t A B _ _
    simp [betaBound]

private lemma one_weight_max (hp : p.Prime) :
    (1 : R p h) ∈ W p h (h * (p - 1)) := by
  have ht := powers_W hp (h * (p - 1)) (0 : Fin h → ℕ)
    (by simp)
  simpa [powers_zero] using ht

private lemma one_weight_lower (hp : p.Prime) (t : ℕ)
    (ht : (1 : R p h) ∈ W p h t) : h * (p - 1) ≤ t := by
  let e : Exponents p h := fun _ => ⟨0, hp.pos⟩
  have he : degree e = 0 := by simp [degree, e]
  have hm : monomial p h e = 1 := by simp [monomial, e]
  apply monomial_weight_exact hp (h * (p - 1)) e (by omega) t
  rwa [hm]

private lemma sharp_max (hp : p.Prime) (hh : 0 < h) :
    SharpData p h (h * (p - 1)) := by
  have hp2 := hp.two_le
  have hn : 0 < h * (p - 1) := Nat.mul_pos hh (by omega)
  apply sharp_block hp (h * (p - 1)) le_rfl
    (p : R p h) 0 0 1 0 1
  · exact one_weight_max hp
  · exact (W p h _).zero_mem
  · simp [nsmul_eq_mul]
  · simp
  · intro t A B ha _
    have hpa : (p : R p h) * A ∈ W p h t :=
      W_of_dvd t (dvd_mul_right _ _)
    have hone : (1 : R p h) ∈ W p h t := by
      simpa using (W p h t).add_mem ha hpa
    simpa [betaBound, hn.ne'] using one_weight_lower hp t hone

private lemma top_times_X_dvd (hp : p.Prime) (i : Fin h) :
    (p : R p h) ∣ monomial p h (topExp hp h) * X p i := by
  have ht := excessive_total_dvd hp
    (values (topExp hp h) + Pi.single i 1) (by
      rw [total_add, total_single, ← degree_eq, top_degree]
      omega)
  rw [powers_add, powers_single, pow_one] at ht
  exact ht

private lemma top_obstruction (hp : p.Prime) (i : Fin h) (q : R p h) :
    ¬ (p : R p h) ∣
      monomial p h (topExp hp h) * (-1 + X p i * q) := by
  intro hd
  have hx := dvd_mul_of_dvd_left (top_times_X_dvd hp i) q
  have ht := dvd_sub hx hd
  apply monomial_not_dvd hp (topExp hp h)
  convert ht using 1
  ring

private lemma powers_weight_of_degree (hp : p.Prime) (s : ℕ)
    (i : Fin h) (k : ℕ) (f : Fin h → ℕ)
    (hd : h * (p - 1) - s ≤ k + total f) :
    X p i ^ k * powers p f ∈ W p h s := by
  have ht := powers_W hp s (Pi.single i k + f)
    (by rw [total_add, total_single]; exact hd)
  rwa [powers_add, powers_single] at ht

private lemma powers_ideal_of_degree (s : ℕ)
    (i : Fin h) (k : ℕ) (f : Fin h → ℕ)
    (hd : s ≤ k + total f) :
    X p i ^ k * powers p f ∈ augmentation p h ^ s := by
  have ht := powers_mem (p := p) (Pi.single i k + f)
  rw [powers_add, powers_single, total_add, total_single] at ht
  exact Ideal.pow_le_pow_right hd ht

private lemma X_pow_two_mul (hp : p.Prime) (i : Fin h) :
    X p i ^ 2 * X p i ^ (p - 2) = X p i ^ p := by
  have := hp.two_le
  rw [← pow_add, show 2 + (p - 2) = p by omega]

private lemma X_pow_succ (hp : p.Prime) (i : Fin h) :
    X p i ^ (p - 2) * X p i = X p i ^ (p - 1) := by
  have := hp.two_le
  rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]

private lemma X_pow_last (hp : p.Prime) (i : Fin h) :
    X p i ^ (p - 1) * X p i = X p i ^ p := by
  rw [← pow_succ, Nat.sub_add_cancel hp.pos]

private lemma sharp_rank_one (hp : p.Prime) (s : ℕ)
    (hs0 : 0 < s) (hs : s < 1 * (p - 1)) :
    SharpData p 1 s := by
  let i : Fin 1 := 0
  let x := X p i
  obtain ⟨q, hq⟩ := X_reduction hp i
  let z := x * (-1 + x * q)
  have hp2 := hp.two_le
  have htop : monomial p 1 (topExp hp 1) = x ^ (p - 1) := by
    simp [monomial_eq, powers, top_values, x, i, Fin.prod_univ_one]
  have hbound : betaBound p 1 s = p - 2 := by
    unfold betaBound
    dsimp
    split_ifs <;> omega
  apply sharp_block hp s hs.le (x ^ 2) 0 0 (x ^ (p - 2)) 0 z
  · have ht := powers_W hp s (Pi.single i (p - 2))
      (by rw [total_single]; omega)
    rwa [powers_single] at ht
  · exact (W p 1 s).zero_mem
  · rw [nsmul_eq_mul]
    exact (X_pow_two_mul hp i).trans hq
  · simp
  · intro t A B ha _
    rw [hbound]
    by_contra! hlt
    have hm : x ^ (p - 2) ∈ augmentation p 1 ^ (t + 1) :=
      Ideal.pow_le_pow_right (show t + 1 ≤ p - 2 by omega)
        (X_pow_mem i (p - 2))
    have hd := ha _ hm
    have hx : (p : R p 1) ∣ x ^ (p - 2) * (x ^ 2 * A) := by
      rw [← mul_assoc, mul_comm (x ^ (p - 2)) (x ^ 2)]
      change (p : R p 1) ∣
        (X p i ^ 2 * X p i ^ (p - 2)) * A
      rw [X_pow_two_mul hp i]
      exact dvd_mul_of_dvd_left (X_dvd hp i) _
    have hz : (p : R p 1) ∣ x ^ (p - 2) * z := by
      rw [mul_sub] at hd
      simpa using dvd_add hd hx
    apply top_obstruction hp i q
    rw [htop]
    unfold z at hz
    rw [← mul_assoc, show x ^ (p - 2) * x = x ^ (p - 1)
      from X_pow_succ hp i] at hz
    exact hz

private lemma sharp_exponents (hp : p.Prime) (i j : Fin h) (hij : i ≠ j)
    (s : ℕ) (hs0 : 0 < s) (hs : s < h * (p - 1)) :
    ∃ f g : Fin h → ℕ,
      total f = h * (p - 1) - s - (p - 1) ∧
      Pi.single i (p - 1) + f + (Pi.single j 1 + g) =
        (fun _ : Fin h => p - 1) ∧
      betaBound p h s ≤ p - 1 + total g := by
  classical
  let P := p - 1
  let N := h * P
  let b : Fin h → ℕ := fun k =>
    if k = i then 0 else if k = j then P - 1 else P
  have hp2 := hp.two_le
  have hP : 1 ≤ P := by unfold P; omega
  have hb : Pi.single i P + b + Pi.single j 1 =
      (fun _ : Fin h => P) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [b, Pi.single_apply, hij, Ne.symm hij]
    · by_cases hkj : k = j
      · subst k
        simp [b, Pi.single_apply, hij, Ne.symm hij]
        omega
      · simp [b, Pi.single_apply, hki, hkj, Ne.symm hki, Ne.symm hkj]
  have htb : P + total b + 1 = N := by
    have ht := congrArg total hb
    rw [total_add, total_add, total_single, total_single, total_const] at ht
    exact ht
  have hs' : s < N := hs
  have hd : N - s - P ≤ total b := by omega
  obtain ⟨f, hf, hfd⟩ := exists_bounded_total b _ hd
  let g : Fin h → ℕ := b - f
  have hfg : f + g = b := by
    funext k
    exact Nat.add_sub_of_le (hf k)
  have hsum : Pi.single i P + f + (Pi.single j 1 + g) =
      (fun _ : Fin h => P) := by
    rw [← hb, ← hfg]
    abel
  have htotal : P + total f + (1 + total g) = N := by
    have ht := congrArg total hsum
    rw [total_add, total_add, total_add, total_single, total_single,
      total_const] at ht
    exact ht
  refine ⟨f, g, hfd, hsum, ?_⟩
  have hbnd : betaBound p h s = min (N - 1) (s + P - 1) := by
    simp [betaBound, hs0.ne', hs, N, P]
  rw [hbnd]
  change min (N - 1) (s + P - 1) ≤ P + total g
  omega

private lemma sharp_product_identity (hp : p.Prime) (i j : Fin h)
    (f g : Fin h → ℕ)
    (he : Pi.single i (p - 1) + f + (Pi.single j 1 + g) =
        (fun _ : Fin h => p - 1)) :
    X p i ^ (p - 1) * powers p f * (X p j * powers p g) =
      monomial p h (topExp hp h) := by
  have ht := congrArg (powers p) he
  rw [powers_add, powers_add, powers_add, powers_single, powers_single,
    pow_one] at ht
  rw [monomial_eq, top_values]
  exact ht

private lemma two_row_obstruction (hp : p.Prime) (i j : Fin h)
    (f g : Fin h → ℕ)
    (he : Pi.single i (p - 1) + f + (Pi.single j 1 + g) =
        (fun _ : Fin h => p - 1))
    (q : R p h) (t : ℕ) (ht : t < p - 1 + total g)
    (A B : R p h)
    (ha : X p i * (-1 + X p i * q) * powers p f - X p i * A ∈ W p h t)
    (hb : 0 - (X p j * A + (-X p i) * B) ∈ W p h t) :
    False := by
  let x := X p i
  let y := X p j
  let F := powers p f
  let G := powers p g
  let a := x ^ (p - 2) * (y * G)
  let b := x ^ (p - 1) * G
  have hp2 := hp.two_le
  have ha' : a ∈ augmentation p h ^ (t + 1) := by
    have hm := powers_ideal_of_degree (p := p) (t + 1) i (p - 2)
      (Pi.single j 1 + g) (by rw [total_add, total_single]; omega)
    rw [powers_add, powers_single, pow_one] at hm
    exact hm
  have hb' : b ∈ augmentation p h ^ (t + 1) :=
    powers_ideal_of_degree (t + 1) i (p - 1) g (by omega)
  have hd1 := ha a ha'
  have hd2 := hb b hb'
  have hax : a * x = b * y := by
    unfold a b
    have hx : x ^ (p - 2) * x = x ^ (p - 1) := X_pow_succ hp i
    rw [← hx]
    ring
  have hbx : (p : R p h) ∣ b * x * B := by
    have hbx' : b * x = x ^ p * G := by
      unfold b
      have hx : x ^ (p - 1) * x = x ^ p := X_pow_last hp i
      rw [← hx]
      ring
    rw [hbx']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (X_dvd hp i) _) _
  have htop : a * x * F = monomial p h (topExp hp h) := by
    rw [hax]
    have ht := sharp_product_identity hp i j f g he
    change x ^ (p - 1) * F * (y * G) =
      monomial p h (topExp hp h) at ht
    rw [← ht]
    unfold b
    ring
  have hd := dvd_add (dvd_sub hd1 hd2) hbx
  apply top_obstruction hp i q
  rw [← htop]
  change (p : R p h) ∣ a * x * F * (-1 + x * q)
  change (p : R p h) ∣
    a * (x * (-1 + x * q) * F - x * A) -
      b * (0 - (y * A + (-x) * B)) + b * x * B at hd
  have heq :
      a * (x * (-1 + x * q) * F - x * A) -
        b * (0 - (y * A + (-x) * B)) + b * x * B =
      a * x * F * (-1 + x * q) := by
    linear_combination -A * hax
  rwa [heq] at hd

private lemma sharp_higher_rank (hp : p.Prime) (hh : 2 ≤ h)
    (s : ℕ) (hs0 : 0 < s) (hs : s < h * (p - 1)) :
    SharpData p h s := by
  let i : Fin h := ⟨0, by omega⟩
  let j : Fin h := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have ht := congrArg Fin.val he
    change 0 = 1 at ht
    omega
  obtain ⟨f, g, hf, he, hg⟩ := sharp_exponents hp i j hij s hs0 hs
  obtain ⟨q, hq⟩ := X_reduction hp i
  let x := X p i
  let y := X p j
  let F := powers p f
  let u := x ^ (p - 1) * F
  let w := x ^ (p - 2) * (y * F)
  let z := x * (-1 + x * q) * F
  have hp2 := hp.two_le
  apply sharp_block hp s hs.le x y (-x) u w z
  · exact powers_weight_of_degree hp s i (p - 1) f (by omega)
  · have hw := powers_weight_of_degree hp s i (p - 2) (Pi.single j 1 + f)
      (by rw [total_add, total_single]; omega)
    rw [powers_add, powers_single, pow_one] at hw
    exact hw
  · unfold u z
    have hx : x ^ (p - 1) * x = x ^ p := X_pow_last hp i
    change x ^ p = (p : R p h) * (x * (-1 + x * q)) at hq
    rw [nsmul_eq_mul]
    calc
      x * (x ^ (p - 1) * F) = (x ^ (p - 1) * x) * F := by ring
      _ = (p : R p h) * (x * (-1 + x * q) * F) := by
        rw [hx, hq]
        ring
  · unfold u w
    have hx : x ^ (p - 2) * x = x ^ (p - 1) := X_pow_succ hp i
    rw [← hx]
    ring
  · intro t A B ha hb
    by_contra! ht
    exact two_row_obstruction hp i j f g he q t (by omega) A B ha hb

private lemma sharp_data (hp : p.Prime) (hh : 0 < h)
    (s : ℕ) (hs : s ≤ h * (p - 1)) : SharpData p h s := by
  by_cases hs0 : s = 0
  · subst s
    exact sharp_zero hp h
  by_cases hsN : s = h * (p - 1)
  · subst s
    exact sharp_max hp hh
  have hs' : s < h * (p - 1) := by omega
  have hs0' : 0 < s := by omega
  by_cases hh1 : h = 1
  · subst h
    exact sharp_rank_one hp s hs0' hs'
  · exact sharp_higher_rank hp (by omega) s hs0' hs'

theorem sharp_beta_and_projective_coefficients
    (hp : p.Prime) (ho : Odd p) (hh : 0 < h)
    (s : ℕ) (hs : s ≤ h * (p - 1)) :
    ∃ (D : Matrix (Fin 3) (Fin 3) (R p h)) (u v : C p h 3),
      weightLE s u ∧ D.mulVec u = p • v ∧
      ∀ (i : ℕ) (w z : Fin (p * i + 1) → C p h 3),
        (∀ j, weightLE s (w j)) →
        (∃ a : C p h 3, w (Fin.last (p * i)) = u + p • a) →
        (∀ j, D.mulVec (w j) = p • z j) →
        (∀ t : ℕ, (∀ j, weightLE t (w j)) ↔ s ≤ t) ∧
        (∀ t : ℕ, (∀ j, filtered D t (z j)) ↔ betaBound p h s ≤ t) := by
  obtain ⟨D, u, v, hu, hd, hinput, houtput⟩ := sharp_data hp hh s hs
  refine ⟨D, u, v, hu, hd, ?_⟩
  intro i w z hw hlast hz
  obtain ⟨a, ha⟩ := hlast
  let j₀ := Fin.last (p * i)
  have hzlast : z j₀ = v + D.mulVec a := by
    apply divided_change hp D u a v (z j₀) hd
    rw [← ha]
    exact hz j₀
  constructor
  · intro t
    constructor
    · intro ht
      have ht' := ht j₀
      change weightLE t (w (Fin.last (p * i))) at ht'
      rw [ha, weight_add_p_iff] at ht'
      exact hinput t ht'
    · intro ht j
      exact weight_mono ht (hw j)
  · intro t
    constructor
    · intro ht
      have ht' := ht j₀
      rw [hzlast, filtered_add_boundary_iff] at ht'
      exact houtput t ht'
    · intro ht j
      exact filtered_mono ht D (z j)
        (beta_no_incoming hp ho hh s hs D (w j) (z j) (hw j) (hz j))

end RankCriteria.DegreeOne
end
end
