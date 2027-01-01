-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.CyclicNorm

@[expose] public section
noncomputable section

namespace RankCriteria.DiagonalChange

open Module

variable {k D C : Type*} [Field k] [AddCommGroup D] [Module k D] [AddCommGroup C] [Module k C]

private def oddFactor (p a : ℕ) (R : End k D) : End k D :=
  ((p-1 : ℕ) : k)⁻¹ • ∑ t ∈ Finset.range (p-1),
    ((a:k)^t)⁻¹ • ∑ l ∈ Finset.range (a^t), R^l

private theorem oddFactor_commute (p a : ℕ) (R T : End k D)
    (h : Commute R T) : Commute (oddFactor p a R) T := by
  change oddFactor p a R * T = T * oddFactor p a R
  unfold oddFactor
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg (fun X : End k D => ((p-1 : ℕ) : k)⁻¹ • X) ?_
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg (fun X : End k D => ((a:k)^t)⁻¹ • X) ?_
  refine Finset.sum_congr rfl ?_
  intro l _
  exact (h.pow_left l).eq

private theorem oddFactor_mul_periodic (p a : ℕ) (R : End k D)
    (j : ℕ) (hj : Even j) :
    oddFactor p a R * periodic p R j = changed p a R j := by
  simp only [periodic, changed, if_pos hj, oddFactor]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, geom_sum_mul]

private theorem norm_mul_oddFactor (p : ℕ) [Fact p.Prime] [CharP k p]
    (a : ℕ) (ha : (a:k) ≠ 0) (R : End k D) (hR : R^p = 1) :
    (R-1)^(p-1) * oddFactor p a R = (R-1)^(p-1) := by
  let N : End k D := (R-1)^(p-1)
  have hNR : N * R = N := by
    have h : N * (R-1) = 0 := by
      dsimp only [N]
      rw [CyclicNorm.norm p R, geom_sum_mul, hR, sub_self]
    rw [mul_sub, mul_one] at h
    exact sub_eq_zero.mp h
  have hpow (l : ℕ) : N * R^l = N := by
    induction l with
    | zero => rw [pow_zero, mul_one]
    | succ l ih => rw [pow_succ, ← mul_assoc, ih, hNR]
  have hsum (n : ℕ) :
      (∑ _l ∈ Finset.range n, N) = (n : k) • N := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, add_smul, one_smul]
  have ht (t : ℕ) :
      N * (((a:k)^t)⁻¹ • ∑ l ∈ Finset.range (a^t), R^l) = N := by
    rw [mul_smul_comm, Finset.mul_sum]
    simp only [hpow, hsum, Nat.cast_pow, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero t ha), one_smul]
  have hp : ((p-1 : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one,
      CharP.cast_eq_zero k p]
    simp
  change N * oddFactor p a R = N
  rw [oddFactor, mul_smul_comm, Finset.mul_sum]
  simp only [ht, hsum, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- Change only the odd components of the auxiliary diagonal.
This preserves every even operation and all commuting actions. -/
theorem adjust {ι : Type*} (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ) (ha : (a:k) ≠ 0)
    (R : End k D) (hR : R^p = 1) (d : End k D) (hd : Commute R d)
    (g : ι → End k D) (hg : ∀ i, Commute R (g i)) (f : ι → End k C)
    (bd : End k C) (Δ : ℕ → C →ₗ[k] D)
    (hΔ : ∀ j i c, Δ j (f i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p R j (Δ j c) + (-1:k)^(j+1) • Δ (j+1) (bd c)) :
    ∃ E : ℕ → C →ₗ[k] D, (∀ j, Even j → E j = Δ j) ∧
      (∀ j c, Δ j c = 0 → E j c = 0) ∧
      (∀ j i c, E j (f i c) = g i (E j c)) ∧
      (∀ c, d (E 0 c) = E 0 (bd c)) ∧
      ∀ j c, d (E (j+1) c) = changed p a R j (E j c) + (-1:k)^(j+1) • E (j+1) (bd c) := by
  let U : End k D := oddFactor p a R
  let E : ℕ → C →ₗ[k] D := fun j =>
    if Even j then Δ j else U.comp (Δ j)
  have heven (j : ℕ) (hj : Even j) : E j = Δ j := by
    simp only [E, if_pos hj]
  have hodd (j : ℕ) (hj : ¬ Even j) (c : C) :
      E j c = U (Δ j c) := by
    simp only [E, if_neg hj, LinearMap.comp_apply]
  have hcomm (T : End k D) (h : Commute R T) (x : D) :
      T (U x) = U (T x) := by
    exact congrArg (fun S : End k D => S x)
      (oddFactor_commute p a R T h).eq.symm
  refine ⟨E, heven, ?_, ?_, ?_, ?_⟩
  · intro j c hzero
    by_cases hj : Even j
    · rw [heven j hj, hzero]
    · rw [hodd j hj c, hzero, map_zero]
  · intro j i c
    by_cases hj : Even j
    · rw [heven j hj, hΔ j i c]
    · rw [hodd j hj (f i c), hodd j hj c, hΔ j i c,
        hcomm (g i) (hg i)]
  · intro c
    rw [heven 0 (by simp)]
    exact hc c
  · intro j c
    have hs : Even (j+1) ↔ ¬ Even j := by
      simp only [Nat.even_iff]
      omega
    by_cases hj : Even j
    · have hnext : ¬ Even (j+1) := fun h => (hs.mp h) hj
      have hterm :
          U (periodic p R j (Δ j c)) = changed p a R j (Δ j c) := by
        exact congrArg (fun S : End k D => S (Δ j c))
          (oddFactor_mul_periodic p a R j hj)
      rw [hodd (j+1) hnext c, heven j hj, hodd (j+1) hnext (bd c),
        hcomm d hd, hz j c, map_add, map_smul, hterm]
    · have hnext : Even (j+1) := hs.mpr hj
      have hfac : changed p a R j * U = periodic p R j := by
        simp only [changed, periodic, if_neg hj]
        exact norm_mul_oddFactor p a ha R hR
      have hterm :
          changed p a R j (U (Δ j c)) = periodic p R j (Δ j c) := by
        exact congrArg (fun S : End k D => S (Δ j c)) hfac
      rw [heven (j+1) hnext, hodd j hj c, hz j c, hterm]

end RankCriteria.DiagonalChange

end
