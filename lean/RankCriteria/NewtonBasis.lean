-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MultiBox

@[expose] public section
noncomputable section

namespace RankCriteria.NewtonBasis

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]

private lemma choose_step (v n : ℕ) :
    ((n + 1 : ℕ) : ZMod p) * (v.choose (n + 1) : ZMod p) =
      ((v : ZMod p) - (n : ZMod p)) * (v.choose n : ZMod p) := by
  by_cases hn : n ≤ v
  · have h : (n + 1) * v.choose (n + 1) = (v - n) * v.choose n := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
      calc
        n.factorial * ((n + 1) * v.choose (n + 1)) =
            (n + 1).factorial * v.choose (n + 1) := by
              rw [Nat.factorial_succ]
              ac_rfl
        _ = v.descFactorial (n + 1) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = (v - n) * v.descFactorial n := by
              rw [Nat.descFactorial_succ]
        _ = n.factorial * ((v - n) * v.choose n) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
              ac_rfl
    simpa only [Nat.cast_mul, Nat.cast_sub hn] using
      congrArg (fun k : ℕ => (k : ZMod p)) h
  · have hlt : v < n := by omega
    have hlt' : v < n + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt']

private lemma mul_affine {n : ℕ} (c : Fin (n + 1) → ZMod p) (a b : ZMod p) :
    ∃ d : Fin (n + 1 + 1) → ZMod p,
      ∀ x : ZMod p,
        (a + b * x) * (∑ i : Fin (n + 1), c i * x ^ i.val) =
          ∑ i : Fin (n + 1 + 1), d i * x ^ i.val := by
  let u : Fin (n + 1 + 1) → ZMod p := Fin.snoc c 0
  let v : Fin (n + 1 + 1) → ZMod p := Fin.cons 0 c
  refine ⟨fun i => a * u i + b * v i, ?_⟩
  intro x
  have hu : (∑ i : Fin (n + 1 + 1), u i * x ^ i.val) =
      ∑ i : Fin (n + 1), c i * x ^ i.val := by
    rw [Fin.sum_univ_castSucc]
    simp [u]
  have hv : (∑ i : Fin (n + 1 + 1), v i * x ^ i.val) =
      x * (∑ i : Fin (n + 1), c i * x ^ i.val) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp [v, pow_succ, mul_assoc, mul_left_comm, mul_comm]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv]

private lemma expand_choose (n : ℕ) (hn : n < p) :
    ∃ c : Fin (n + 1) → ZMod p,
      ∀ x : ZMod p, ((-x).val.choose n : ZMod p) =
        ∑ i : Fin (n + 1), c i * x ^ i.val := by
  induction n with
  | zero =>
      refine ⟨fun _ => 1, ?_⟩
      intro x
      simp
  | succ n ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      let t : ZMod p := ((n + 1 : ℕ) : ZMod p)
      have ht : t ≠ 0 := by
        intro he
        have hdvd := (CharP.cast_eq_zero_iff (ZMod p) p (n + 1)).mp he
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn hdvd
      obtain ⟨d, hd⟩ := mul_affine c (t⁻¹ * (-(n : ZMod p))) (-t⁻¹)
      refine ⟨d, ?_⟩
      intro x
      have h : t * ((-x).val.choose (n + 1) : ZMod p) =
          (-x - (n : ZMod p)) * ((-x).val.choose n : ZMod p) := by
        simpa only [ZMod.natCast_zmod_val] using
          choose_step (p := p) (-x).val n
      rw [← hd x, ← hc x]
      calc
        _ = t⁻¹ * (t * ((-x).val.choose (n + 1) : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
        _ = _ := by
              rw [h]
              ring

theorem expand (n : ℕ) (hn : n < p) :
    ∃ c : Fin (n+1) → ZMod p,
      ∀ x : ZMod p, digit n (-x) = ∑ i : Fin (n+1), c i * x ^ i.val := by
  by_cases h : n = 0
  · subst n
    refine ⟨fun _ => 1, ?_⟩
    intro x
    simp [digit]
  · obtain ⟨c, hc⟩ := expand_choose (p := p) n hn
    refine ⟨fun i => -c i, ?_⟩
    intro x
    simp only [digit, if_neg h, hc x, neg_mul, Finset.sum_neg_distrib]

end RankCriteria.NewtonBasis

end
