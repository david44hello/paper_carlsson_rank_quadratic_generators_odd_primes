-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorEntry

@[expose] public section
noncomputable section

namespace RankCriteria.TensorBound

open Module

open TensorEntry
variable {k A J : Type*} [Field k] [Fintype A] [Fintype J] [DecidableEq J]
variable {ι : Type*} [DecidableEq ι]

theorem increase (w : A → ι → ℕ) (i : ι) (t u : Matrix A A k)
    (ht : triangular w i t) (hu : triangular w i u)
    (q : ι → ℕ) (f : A → (J → A) → k)
    (hf : ∀ b x, f b x ≠ 0 → ∀ j, q j + w b j ≤ total w x j) :
    ∀ b x, (operate J t u - 1) f b x ≠ 0 →
      ∀ j, q j + (if j = i then 1 else 0) + w b j ≤ total w x j := by
  classical
  intro b x hne j
  by_contra hfail
  have hoff : ∀ (c : A) (y : J → A), b ≠ c ∨ y ≠ x →
      t b c * (power J u y x * f c y) = 0 := by
    intro c y hdiff
    by_contra hterm
    have htbc : t b c ≠ 0 := by
      intro hz
      exact hterm (by rw [hz, zero_mul])
    have hp : power J u y x ≠ 0 := by
      intro hz
      exact hterm (by rw [hz, zero_mul, mul_zero])
    have hfcy : f c y ≠ 0 := by
      intro hz
      exact hterm (by rw [hz, mul_zero, mul_zero])
    have hslot (l : J) : u (y l) (x l) ≠ 0 := by
      intro hz
      apply hp
      change (∏ r : J, u (y r) (x r)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ l) hz
    have hweak (l : J) : w (y l) j ≤ w (x l) j := by
      by_cases he : y l = x l
      · rw [he]
      · have hs := hu.2 (y l) (x l) (hslot l) he j
        omega
    have htotal : total w y j ≤ total w x j := by
      unfold total
      exact Finset.sum_le_sum fun l _ => hweak l
    have hbound := hf c y hfcy j
    have hbc : b = c := by
      by_contra hbc
      have hs := ht.2 b c htbc hbc j
      omega
    have hyx : y ≠ x := hdiff.resolve_left (fun h => h hbc)
    subst c
    by_cases hji : j = i
    · obtain ⟨l, hl⟩ : ∃ l : J, y l ≠ x l := by
        by_contra! hall
        exact hyx (funext hall)
      have hstrict : total w y j < total w x j := by
        unfold total
        apply Finset.sum_lt_sum (fun r _ => hweak r)
        refine ⟨l, Finset.mem_univ l, ?_⟩
        have hs := hu.2 (y l) (x l) (hslot l) hl j
        rw [if_pos hji] at hs
        omega
      rw [if_pos hji] at hfail
      omega
    · rw [if_neg hji] at hfail
      omega
  apply hne
  change (∑ c, t b c * ∑ y, power J u y x * f c y) - f b x = 0
  apply sub_eq_zero.mpr
  simp only [Finset.mul_sum]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single x]
    · have hxx : power J u x x = 1 := by
        change (∏ l : J, u (x l) (x l)) = 1
        exact Finset.prod_eq_one fun l _ => hu.1 (x l)
      simp only [ht.1 b, hxx, one_mul]
    · intro y _ hy
      exact hoff b y (Or.inr hy)
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro y _
    exact hoff c y (Or.inl (Ne.symm hc))
  · simp

end RankCriteria.TensorBound

end
