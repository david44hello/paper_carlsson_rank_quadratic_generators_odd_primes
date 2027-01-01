-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupData

@[expose] public section
noncomputable section

namespace RankCriteria.CupFilter

open Module

open CupData Weight
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ}

private lemma single_sum (i : Fin n) (w : Fin n → ℕ) :
    (∑ j, (Pi.single i 1 : Fin n → ℕ) j * w j) = w i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private lemma cost_joinWord (P : ℕ) (a : Fin n → ℕ)
    (x y : Monomial m n) (hd : Disjoint x.1 y.1) :
    cost P a (joinWord x y) = cost P a x + cost P a y := by
  simp only [cost, joinWord, Finset.card_union_of_disjoint hd,
    Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]
  omega

theorem filtered (v : Monomial m n → V) (mul : Monomial m n → End k V)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → mul x (v y) = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ t : k, t ≠ 0 ∧ mul x (v y) = t • v (joinWord x y))
    (P : ℕ) (a : Fin n → ℕ)
    (F : ℕ → Submodule k V)
    (hunit : v (∅, 0) ∈ F 0)
    (ho : ∀ i, v ({i}, 0) ∈ F P)
    (he : ∀ i, v (pureEven m i 1) ∈ F (u P (a i)))
    (hm : ∀ (x y : Monomial m n) (b d : ℕ), v x ∈ F b → v y ∈ F d →
      mul x (v y) ∈ F (b+d)) :
    ∀ x, v x ∈ F (cost P a x) := by
  classical
  have step (x y : Monomial m n) (hd : Disjoint x.1 y.1)
      (hx : v x ∈ F (cost P a x)) (hy : v y ∈ F (cost P a y)) :
      v (joinWord x y) ∈ F (cost P a (joinWord x y)) := by
    obtain ⟨t, ht, heq⟩ := hprod x y hd
    have h := hm x y (cost P a x) (cost P a y) hx hy
    rw [heq] at h
    rw [cost_joinWord P a x y hd]
    simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using
      (F (cost P a x + cost P a y)).smul_mem t⁻¹ h
  have aux (r : ℕ) : ∀ x : Monomial m n,
      x.1.card + (∑ i, x.2 i) < r → v x ∈ F (cost P a x) := by
    induction r with
    | zero =>
      intro x hx
      exact (Nat.not_lt_zero _ hx).elim
    | succ r ih =>
      rintro ⟨s, f⟩ hr
      change s.card + (∑ i, f i) < r.succ at hr
      by_cases hs : s.Nonempty
      · obtain ⟨i, hi⟩ := hs
        have hd : Disjoint ({i} : Finset (Fin m)) (s.erase i) := by
          simp
        have hu : ({i} : Finset (Fin m)) ∪ s.erase i = s := by
          ext j
          by_cases hji : j = i
          · subst j
            simp [hi]
          · simp [hji]
        have hy := ih (s.erase i, f) (by
          change (s.erase i).card + (∑ j, f j) < r
          have hc := Finset.card_union_of_disjoint hd
          rw [hu, Finset.card_singleton] at hc
          omega)
        have hx : v ({i}, 0) ∈ F (cost P a ({i}, 0)) := by
          simpa [cost] using ho i
        have hj : joinWord ({i}, 0) (s.erase i, f) = (s, f) := by
          simp only [joinWord, hu, zero_add]
        rw [← hj]
        exact step ({i}, 0) (s.erase i, f) hd hx hy
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        by_cases hf : ∃ i, f i ≠ 0
        · obtain ⟨i, hi⟩ := hf
          let g : Fin n → ℕ := fun j => if j = i then f j - 1 else f j
          have hfg : (Pi.single i 1 : Fin n → ℕ) + g = f := by
            funext j
            by_cases hji : j = i
            · subst j
              simp only [Pi.add_apply, Pi.single_eq_same, g, if_true]
              omega
            · simp [g, hji, Pi.single_eq_of_ne hji]
          have hs1 : (∑ j, (Pi.single i 1 : Fin n → ℕ) j) = 1 := by
            simpa using single_sum i (fun _ => 1)
          have hsum : (∑ j, f j) = 1 + ∑ j, g j := by
            rw [← hfg]
            simp only [Pi.add_apply, Finset.sum_add_distrib, hs1]
          have hy := ih (∅, g) (by
            change (∅ : Finset (Fin m)).card + (∑ j, g j) < r
            rw [hsum] at hr
            omega)
          have hx : v (pureEven m i 1) ∈ F (cost P a (pureEven m i 1)) := by
            have hc : cost P a (pureEven m i 1) = u P (a i) := by
              simp only [cost, pureEven, Finset.card_empty, zero_mul, zero_add]
              exact single_sum i (fun j => u P (a j))
            rw [hc]
            exact he i
          have hj : joinWord (pureEven m i 1) (∅, g) = (∅, f) := by
            simp only [joinWord, pureEven, Finset.empty_union, hfg]
          rw [← hj]
          exact step (pureEven m i 1) (∅, g) (by simp [pureEven]) hx hy
        · have hf0 : f = 0 := by
            funext i
            change f i = 0
            by_contra hi
            exact hf ⟨i, hi⟩
          subst f
          simpa [cost] using hunit
  intro x
  exact aux _ x (Nat.lt_succ_self _)

end RankCriteria.CupFilter

end
