-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section

noncomputable section

namespace RankCriteria.Weight

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {m n : ℕ}

theorem card_divisors (x : Monomial m n) :
    (divisors x).card = 2 ^ x.1.card * ∏ i, (x.2 i + 1) := by
  change (x.1.powerset ×ˢ
    (Fintype.piFinset (fun i : Fin n => Finset.range (x.2 i + 1)))).card = _
  rw [Finset.card_product, Finset.card_powerset, Fintype.card_piFinset]
  simp only [Finset.card_range]

private lemma divisors_pos (x : Monomial m n) :
    0 < (divisors x).card := by
  rw [card_divisors]
  exact Nat.mul_pos (by positivity)
    (Finset.prod_pos fun i _ => Nat.succ_pos _)

private lemma log_two_pos : 0 < Real.log 2 := by
  exact Real.log_pos (by norm_num)

private lemma logb_two_pow (k : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  unfold Real.logb
  rw [Real.log_pow]
  exact (div_eq_iff log_two_pos.ne').mpr rfl

private lemma logb_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  unfold Real.logb
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private lemma logb_two_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y := by
  unfold Real.logb
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

private lemma logb_two_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.logb 2 x < Real.logb 2 y := by
  unfold Real.logb
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

private lemma log_tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    y * (Real.log x - Real.log y) ≤ x - y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  calc
    _ ≤ y * (x / y - 1) := mul_le_mul_of_nonneg_left h hy.le
    _ = x - y := by
      rw [mul_sub, mul_one, mul_comm y (x / y), div_mul_cancel₀ _ hy.ne']

private lemma log_ratio_strict (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    x * Real.log (y + 1) < y * Real.log (x + 1) := by
  have hA : 0 < x / 2 + 1 := by positivity
  have hB : 0 < x + 1 := by positivity
  have hC : 0 < y + 1 := by linarith
  have h₁ := log_tangent 1 (x / 2 + 1) (by norm_num) hA
  rw [Real.log_one] at h₁
  have h₂ := log_tangent (x / 2 + 1) (x + 1) hA hB
  have h₃ := log_tangent (y + 1) (x + 1) hC hB
  have hlow : x < (x + 1) * Real.log (x + 1) := by
    by_contra! hn
    linarith only [mul_le_mul_of_nonneg_left h₁ hB.le,
      mul_le_mul_of_nonneg_left h₂ hA.le,
      mul_le_mul_of_nonneg_left hn hA.le, sq_pos_of_pos hx]
  by_contra! hn
  linarith only [mul_lt_mul_of_pos_left hlow (sub_pos.mpr hxy),
    mul_le_mul_of_nonneg_left h₃ hx.le,
    mul_le_mul_of_nonneg_left hn hB.le]

private lemma letter_bound (P a j : ℕ) (hP : 0 < P) (ha : 1 ≤ a)
    (hj : j ≤ a) :
    (j : ℝ) * (u P a : ℝ) ≤ (P : ℝ) * Real.logb 2 ((j : ℝ) + 1) ∧
    (0 < j → j < a →
      (j : ℝ) * (u P a : ℝ) < (P : ℝ) * Real.logb 2 ((j : ℝ) + 1)) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have ha' : (0 : ℝ) < a := by
    exact_mod_cast (show 0 < a by omega)
  have hlog : 0 ≤ Real.logb 2 ((a : ℝ) + 1) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg (by linarith)) log_two_pos.le
  have hu : (u P a : ℝ) ≤
      (P : ℝ) * Real.logb 2 ((a : ℝ) + 1) / (a : ℝ) := by
    unfold u
    exact Nat.floor_le (div_nonneg (mul_nonneg hP'.le hlog) ha'.le)
  have hcap : (a : ℝ) * (u P a : ℝ) ≤
      (P : ℝ) * Real.logb 2 ((a : ℝ) + 1) := by
    rw [mul_comm]
    exact (le_div_iff₀ ha').mp hu
  rcases eq_or_lt_of_le hj with rfl | hja
  · exact ⟨hcap, fun _ h => (lt_irrefl _ h).elim⟩
  by_cases hj₀ : j = 0
  · simp [hj₀, Real.logb]
  have hj' : (0 : ℝ) < j := by
    exact_mod_cast Nat.pos_of_ne_zero hj₀
  have hja' : (j : ℝ) < a := by exact_mod_cast hja
  have hs : (j : ℝ) * Real.logb 2 ((a : ℝ) + 1) <
      (a : ℝ) * Real.logb 2 ((j : ℝ) + 1) := by
    unfold Real.logb
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_lt_div_of_pos_right
      (log_ratio_strict (j : ℝ) (a : ℝ) hj' hja') log_two_pos
  have hstrict : (j : ℝ) * (u P a : ℝ) <
      (P : ℝ) * Real.logb 2 ((j : ℝ) + 1) := by
    by_contra! hn
    linarith only [mul_le_mul_of_nonneg_left hcap hj'.le,
      mul_lt_mul_of_pos_left hs hP',
      mul_le_mul_of_nonneg_left hn ha'.le]
  exact ⟨hstrict.le, fun _ _ => hstrict⟩

private lemma logb_even_product (s : Finset (Fin n)) (f : Fin n → ℕ) :
    Real.logb 2 (∏ i ∈ s, ((f i : ℝ) + 1)) =
      ∑ i ∈ s, Real.logb 2 ((f i : ℝ) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.logb]
  | @insert i s hi ih =>
    have h₁ : 0 < (f i : ℝ) + 1 := by positivity
    have h₂ : 0 < ∏ k ∈ s, ((f k : ℝ) + 1) :=
      Finset.prod_pos fun k _ => by positivity
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      logb_mul_pos h₁ h₂, ih]

private lemma logb_divisors (x : Monomial m n) :
    Real.logb 2 ((divisors x).card : ℝ) =
      (x.1.card : ℝ) + ∑ i, Real.logb 2 ((x.2 i : ℝ) + 1) := by
  have h₁ : 0 < (2 : ℝ) ^ x.1.card := by positivity
  have h₂ : 0 < ∏ i, ((x.2 i : ℝ) + 1) :=
    Finset.prod_pos fun i _ => by positivity
  rw [card_divisors]
  push_cast
  rw [logb_mul_pos h₁ h₂, logb_two_pow, logb_even_product]

private lemma pow_two_sum (s : Finset (Fin n)) (f : Fin n → ℕ) :
    (2 : ℕ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (2 : ℕ) ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, pow_add, Finset.prod_insert hi, ih]

theorem cost_bound (P : ℕ) (hP : 0 < P) (a : Fin n → ℕ)
    (x : Monomial m n) (B : Finset (Monomial m n))
    (ha : ∀ i, a i ∈ Finset.Icc 1 P) (hx : ∀ i, x.2 i ≤ a i)
    (hB : divisors x ⊆ B) :
    cost P a x ≤ ⌊(P : ℝ) * Real.logb 2 (B.card : ℝ)⌋₊ ∧
    ((∃ i, 0 < x.2 i ∧ x.2 i < a i) →
      (cost P a x : ℝ) < (P : ℝ) * Real.logb 2 (B.card : ℝ)) ∧
    (∀ h : ℕ, h * P ≤ cost P a x → 2 ^ h ≤ B.card) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hD : (0 : ℝ) < (divisors x).card := by
    exact_mod_cast divisors_pos x
  have hDB : ((divisors x).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hB
  have hlog := mul_le_mul_of_nonneg_left (logb_two_mono hD hDB) hP'.le
  rw [logb_divisors, mul_add, Finset.mul_sum] at hlog
  have hletter (i : Fin n) :=
    letter_bound P (a i) (x.2 i) hP (Finset.mem_Icc.mp (ha i)).1 (hx i)
  have hreal : (cost P a x : ℝ) ≤
      (P : ℝ) * Real.logb 2 (B.card : ℝ) := by
    refine le_trans ?_ hlog
    unfold cost
    push_cast
    rw [mul_comm (x.1.card : ℝ) (P : ℝ)]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => (hletter i).1)
  refine ⟨Nat.le_floor hreal, ?_, ?_⟩
  · rintro ⟨i, hi, hia⟩
    refine lt_of_lt_of_le ?_ hlog
    unfold cost
    push_cast
    rw [mul_comm (x.1.card : ℝ) (P : ℝ)]
    exact add_lt_add_of_le_of_lt le_rfl
      (Finset.sum_lt_sum (fun k _ => (hletter k).1)
        ⟨i, Finset.mem_univ i, (hletter i).2 hi hia⟩)
  · intro h hh
    have hh' : (h : ℝ) * (P : ℝ) ≤ (cost P a x : ℝ) := by
      exact_mod_cast hh
    by_contra! hbad
    have hbad' : (B.card : ℝ) < (2 : ℝ) ^ h := by
      exact_mod_cast hbad
    have hlt := logb_two_strict (lt_of_lt_of_le hD hDB) hbad'
    rw [logb_two_pow] at hlt
    linarith only [hh', hreal, mul_lt_mul_of_pos_left hlt hP']

theorem cost_equality (P h : ℕ) (hP : 0 < P) (hp : Odd (P + 1))
    (a : Fin n → ℕ) (x : Monomial m n) (B : Finset (Monomial m n))
    (ha : ∀ i, a i ∈ Finset.Icc 1 P) (hx : ∀ i, x.2 i ≤ a i)
    (hB : divisors x ⊆ B) (hcard : B.card = 2 ^ h)
    (hcost : h * P ≤ cost P a x) :
    B = divisors x ∧ cost P a x = h * P ∧
    ∃ t : Fin n → ℕ, x.1.card + ∑ i, t i = h ∧
      (∀ i, x.2 i + 1 = 2 ^ t i) ∧
      (∀ i, 0 < x.2 i →
        0 < t i ∧ a i = x.2 i ∧ 2 ^ t i < P + 1 ∧
        x.2 i * u P (a i) = P * t i ∧ (2 ^ t i - 1) ∣ P * t i) := by
  have hbc := cost_bound P hP a x B ha hx hB
  have hdc : 2 ^ h ≤ (divisors x).card :=
    (cost_bound P hP a x (divisors x) ha hx (by simp)).2.2 h hcost
  have hEq : B = divisors x := by
    symm
    apply Finset.eq_of_subset_of_card_le hB
    rw [hcard]
    exact hdc
  have hdcard : (divisors x).card = 2 ^ h := by
    rw [← hEq, hcard]
  have hlog : (P : ℝ) * Real.logb 2 (B.card : ℝ) =
      ((h * P : ℕ) : ℝ) := by
    rw [hcard]
    push_cast
    rw [logb_two_pow, mul_comm]
  have heq : cost P a x = h * P := by
    apply le_antisymm _ hcost
    have hle := hbc.1
    rw [hlog, Nat.floor_natCast] at hle
    exact hle
  have hpow (i : Fin n) : ∃ k : ℕ, x.2 i + 1 = 2 ^ k := by
    have hd : x.2 i + 1 ∣ 2 ^ h := by
      rw [← hdcard, card_divisors]
      have hi : x.2 i + 1 ∣ ∏ j, (x.2 j + 1) :=
        Finset.dvd_prod_of_mem (fun j => x.2 j + 1) (Finset.mem_univ i)
      exact dvd_mul_of_dvd_right hi _
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨k, hk⟩
  choose t ht using hpow
  have hexp : x.1.card + ∑ i, t i = h := by
    apply (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective
    change (2 : ℕ) ^ (x.1.card + ∑ i, t i) = 2 ^ h
    rw [pow_add, pow_two_sum, ← hdcard, card_divisors]
    simp_rw [ht]
  have hline (i : Fin n) : x.2 i * u P (a i) ≤ P * t i := by
    have hl :=
      (letter_bound P (a i) (x.2 i) hP
        (Finset.mem_Icc.mp (ha i)).1 (hx i)).1
    have hr : (x.2 i : ℝ) + 1 = (2 : ℝ) ^ t i := by
      exact_mod_cast ht i
    rw [hr, logb_two_pow] at hl
    exact_mod_cast hl
  have hsum : (∑ i, x.2 i * u P (a i)) = ∑ i, P * t i := by
    have hh := heq
    unfold cost at hh
    rw [← hexp, add_mul] at hh
    rw [← Finset.mul_sum, mul_comm P]
    exact Nat.add_left_cancel hh
  have htight (i : Fin n) : x.2 i * u P (a i) = P * t i := by
    apply le_antisymm (hline i)
    by_contra! hi
    have hlt : (∑ k, x.2 k * u P (a k)) < ∑ k, P * t k :=
      Finset.sum_lt_sum (fun k _ => hline k)
        ⟨i, Finset.mem_univ i, hi⟩
    exact (ne_of_lt hlt) hsum
  refine ⟨hEq, heq, t, hexp, ht, ?_⟩
  intro i hi
  have hai : a i = x.2 i := by
    by_contra hne
    have hlt := hbc.2.1 ⟨i, hi, lt_of_le_of_ne (hx i) (Ne.symm hne)⟩
    rw [hlog, heq] at hlt
    exact (lt_irrefl _) hlt
  have hti : 0 < t i := by
    by_contra! hn
    have hh := ht i
    rw [show t i = 0 by omega, pow_zero] at hh
    omega
  have hlt : 2 ^ t i < P + 1 := by
    have htop := (Finset.mem_Icc.mp (ha i)).2
    have hh := ht i
    have hk : t i = t i - 1 + 1 := by omega
    rw [hk, pow_succ] at hh ⊢
    obtain ⟨r, hr⟩ := hp
    omega
  refine ⟨hti, hai, hlt, htight i, ?_⟩
  rw [← ht i, Nat.add_sub_cancel]
  exact ⟨u P (a i), (htight i).symm⟩

private lemma u₀_le (P a j : ℕ) (hj : j ∈ Finset.Icc 1 a) :
    u₀ P a ≤ P * Nat.log 2 (j + 1) / j := by
  unfold u₀
  rw [dif_pos (show (Finset.Icc 1 a).Nonempty from ⟨j, hj⟩)]
  exact Finset.inf'_le _ hj

theorem deficit_excess (P h e : ℕ) (hP : 0 < P) (a : Fin n → ℕ)
    (x : Monomial m n) (B : Finset (Monomial m n))
    (ha : ∀ i, a i ∈ Finset.Icc 1 P) (hx : ∀ i, x.2 i ≤ a i)
    (hB : divisors x ⊆ B) (hdef : B.card < 2 ^ h)
    (o : Fin m → ℕ) (d : (i : Fin n) → Fin (x.2 i) → ℕ)
    (hd : ∀ i k, d i k ≤ u₀ P (a i))
    (htotal : (∑ k ∈ x.1, o k) + (∑ i, ∑ k, d i k) = h * P + e) :
    x.1.card + (∑ i, Nat.log 2 (x.2 i + 1)) < h ∧
    (∀ i k, d i k ≤ P) ∧
    (∀ i, (∑ k, d i k) ≤ P * Nat.log 2 (x.2 i + 1)) ∧
    P + e ≤ (∑ k ∈ x.1, (o k - P)) ∧
    (∃ k ∈ x.1, P < o k) := by
  have hpow :
      2 ^ (x.1.card + ∑ i, Nat.log 2 (x.2 i + 1)) ≤
        (divisors x).card := by
    rw [pow_add, pow_two_sum, card_divisors]
    apply Nat.mul_le_mul_left
    apply Finset.prod_le_prod
    intro i _
    apply Nat.pow_log_le_self
    omega
  have hshort : x.1.card + (∑ i, Nat.log 2 (x.2 i + 1)) < h := by
    have hlt := lt_of_le_of_lt (hpow.trans (Finset.card_le_card hB)) hdef
    exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).lt_iff_lt.mp hlt
  have hu (i : Fin n) : u₀ P (a i) ≤ P := by
    have h₁ : 1 ∈ Finset.Icc 1 (a i) :=
      Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp (ha i)).1⟩
    have hs := u₀_le P (a i) 1 h₁
    have hl : Nat.log 2 (1 + 1) = 1 := by decide
    rw [hl, mul_one, Nat.div_one] at hs
    exact hs
  have hdP (i : Fin n) (k : Fin (x.2 i)) : d i k ≤ P :=
    (hd i k).trans (hu i)
  have heven (i : Fin n) :
      (∑ k, d i k) ≤ P * Nat.log 2 (x.2 i + 1) := by
    calc
      _ ≤ ∑ _k : Fin (x.2 i), u₀ P (a i) :=
        Finset.sum_le_sum fun k _ => hd i k
      _ = x.2 i * u₀ P (a i) := by simp
      _ ≤ P * Nat.log 2 (x.2 i + 1) := by
        by_cases hz : x.2 i = 0
        · simp [hz]
        have hj : x.2 i ∈ Finset.Icc 1 (a i) :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, hx i⟩
        have hw := u₀_le P (a i) (x.2 i) hj
        rw [mul_comm (x.2 i)]
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)).mp hw
  have hodd : (∑ k ∈ x.1, o k) ≤
      x.1.card * P + ∑ k ∈ x.1, (o k - P) := by
    calc
      _ ≤ ∑ k ∈ x.1, (P + (o k - P)) :=
        Finset.sum_le_sum fun k _ => by omega
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp
  have heven_total : (∑ i, ∑ k, d i k) ≤
      (∑ i, Nat.log 2 (x.2 i + 1)) * P := by
    rw [mul_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => heven i
  have hroom := Nat.mul_le_mul_right P
    (show x.1.card + (∑ i, Nat.log 2 (x.2 i + 1)) + 1 ≤ h from hshort)
  rw [add_mul, add_mul, one_mul] at hroom
  have hexcess : P + e ≤ ∑ k ∈ x.1, (o k - P) := by
    omega
  refine ⟨hshort, hdP, heven, hexcess, ?_⟩
  by_contra! hnone
  have hz : (∑ k ∈ x.1, (o k - P)) = 0 :=
    Finset.sum_eq_zero fun k hk => Nat.sub_eq_zero_of_le (hnone k hk)
  omega

end RankCriteria.Weight

end

end
