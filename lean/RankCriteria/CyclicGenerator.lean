-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicGenerator

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private lemma commute_scale_end {R X : End k V} (h : Commute R X) (c : k) :
    Commute R (c • X) := by
  change R * (c • X) = (c • X) * R
  rw [mul_smul_comm, smul_mul_assoc, h.eq]

private lemma commute_difference (R : End k V) : Commute R (R - 1) := by
  change R * (R - 1) = (R - 1) * R
  noncomm_ring

private lemma power_difference (R : End k V) (n : ℕ) :
    ∃ q : End k V, Commute R q ∧
      R ^ n - 1 = (R - 1) * ((n : k) • (1 : End k V) + (R - 1) * q) := by
  induction n with
  | zero =>
    exact ⟨0, Commute.zero_right R, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, he⟩ := ih
    refine ⟨q + ((n : k) • (1 : End k V) + (R - 1) * q), ?_, ?_⟩
    · exact hq.add_right
        ((commute_scale_end (Commute.one_right R) (n : k)).add_right
          ((commute_difference R).mul_right hq))
    · rw [Nat.cast_succ, add_smul, one_smul, pow_succ']
      calc
        R * R ^ n - 1 = R * (R ^ n - 1) + (R - 1) := by
          noncomm_ring
        _ = _ := by
          rw [he]
          generalize (n : k) • (1 : End k V) = X
          noncomm_ring

private lemma scale_difference (D q : End k V) (c : k) (hc : c ≠ 0) :
    c⁻¹ • (D * (c • (1 : End k V) + D * q)) =
      D * (1 + D * (c⁻¹ • q)) := by
  rw [← mul_smul_comm, smul_add, smul_smul, inv_mul_cancel₀ hc,
    one_smul, ← mul_smul_comm]

private lemma sum_difference (R : End k V) (a : ℕ) (ha : (a : k) ≠ 0)
    (m : ℕ) :
    ∃ q : End k V, Commute R q ∧
      (∑ j ∈ Finset.range m, ((a : k) ^ j)⁻¹ • (R ^ (a ^ j) - 1)) =
        (R - 1) * ((m : k) • (1 : End k V) + (R - 1) * q) := by
  induction m with
  | zero =>
    exact ⟨0, Commute.zero_right R, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨r, hr, hf⟩ := power_difference R (a ^ m)
    refine ⟨q + ((a : k) ^ m)⁻¹ • r,
      hq.add_right (commute_scale_end hr _), ?_⟩
    rw [Finset.sum_range_succ, he, hf, Nat.cast_pow,
      scale_difference _ _ _ (pow_ne_zero m ha),
      Nat.cast_succ, add_smul, one_smul]
    noncomm_ring

private lemma geometric_products (x : End k V) (n : ℕ) :
    ∃ s : End k V, (x - 1) * s = x ^ n - 1 ∧
      s * (x - 1) = x ^ n - 1 := by
  induction n with
  | zero =>
    exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, ht⟩ := ih
    refine ⟨s + x ^ n, ?_, ?_⟩
    · rw [mul_add, hs, pow_succ']
      noncomm_ring
    · rw [add_mul, ht, pow_succ]
      noncomm_ring

private lemma unit_one_add (x : End k V) (n : ℕ) (hx : x ^ n = 0) :
    IsUnit (1 + x) := by
  obtain ⟨s, hs, ht⟩ := geometric_products (-x) n
  have hn : (-x) ^ n = 0 := by
    rw [neg_pow, hx, mul_zero]
  have he : -x - 1 = -(1 + x) := by
    abel
  rw [hn, zero_sub, he, neg_mul] at hs
  rw [hn, zero_sub, he, mul_neg] at ht
  exact ⟨⟨1 + x, s, neg_inj.mp hs, neg_inj.mp ht⟩, rfl⟩

private lemma power_one_add (D Q : End k V) (n : ℕ) :
    ∃ W : End k V, (1 + D * Q) ^ n = 1 + D * W := by
  obtain ⟨s, hs, _⟩ := geometric_products (1 + D * Q) n
  have he : 1 + D * Q - 1 = D * Q := by
    abel
  rw [he, mul_assoc] at hs
  refine ⟨Q * s, ?_⟩
  rw [hs]
  abel

private lemma unit_and_power (D Q : End k V) (n : ℕ)
    (h : Commute D Q) (hn : D ^ (n + 1) = 0) :
    IsUnit (1 + D * Q) ∧ (D * (1 + D * Q)) ^ n = D ^ n := by
  have hnil : (D * Q) ^ (n + 1) = 0 := by
    rw [h.mul_pow, hn, zero_mul]
  refine ⟨unit_one_add (D * Q) (n + 1) hnil, ?_⟩
  have hc : Commute D (1 + D * Q) :=
    (Commute.one_right D).add_right ((Commute.refl D).mul_right h)
  obtain ⟨W, hW⟩ := power_one_add D Q n
  rw [hc.mul_pow, hW, mul_add, mul_one, ← mul_assoc,
    ← pow_succ, hn, zero_mul, add_zero]

private lemma cast_prime_sub_one_ne_zero (k : Type*) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    ((p - 1 : ℕ) : k) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  intro h
  have hd : p ∣ p - 1 := (CharP.cast_eq_zero_iff k p (p - 1)).mp h
  have hle := Nat.le_of_dvd (show 0 < p - 1 by omega) hd
  omega

theorem factor (p : ℕ) [Fact p.Prime] [CharP k p] (R : End k V) (hn : (R-1)^p = 0)
    (a : ℕ) (ha : (a:k) ≠ 0) :
    let z := ((p-1 : ℕ) : k)⁻¹ • ∑ j ∈ Finset.range (p-1),
      ((a:k)^j)⁻¹ • (R^(a^j) - 1)
    ∃ U : End k V, Commute R U ∧ IsUnit U ∧ z = (R-1)*U ∧ z^(p-1) = (R-1)^(p-1) := by
  intro z
  have hp : p.Prime := Fact.out
  have hpm : ((p - 1 : ℕ) : k) ≠ 0 := cast_prime_sub_one_ne_zero k p
  obtain ⟨q, hq, hs⟩ := sum_difference R a ha (p - 1)
  let Q : End k V := ((p - 1 : ℕ) : k)⁻¹ • q
  have hQ : Commute R Q := commute_scale_end hq _
  have hz : z = (R - 1) * (1 + (R - 1) * Q) := by
    unfold z
    rw [hs]
    exact scale_difference (R - 1) q _ hpm
  have hDQ : Commute (R - 1) Q := by
    change (R - 1) * Q = Q * (R - 1)
    rw [sub_mul, mul_sub, hQ.eq, one_mul, mul_one]
  have hn' : (R - 1) ^ (p - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel hp.pos]
    exact hn
  obtain ⟨hu, he⟩ := unit_and_power (R - 1) Q (p - 1) hDQ hn'
  refine ⟨1 + (R - 1) * Q, ?_, hu, hz, ?_⟩
  · exact (Commute.one_right R).add_right ((commute_difference R).mul_right hQ)
  · rw [hz]
    exact he

end RankCriteria.CyclicGenerator

end
