-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupData

@[expose] public section
noncomputable section

namespace RankCriteria.CupOrder

open Module

open CupData Weight
variable {m n : ℕ}

private def wordDigit (i : Fin m ⊕ Fin n) (x : Monomial m n) : ℕ :=
  match i with
  | .inl j => if j ∈ x.1 then 1 else 0
  | .inr j => x.2 j

private def digitCap (a : Fin n → ℕ) (i : Fin m ⊕ Fin n) : ℕ :=
  match i with
  | .inl _ => 1
  | .inr j => a j

private lemma wordDigit_add (i : Fin m ⊕ Fin n) (x y : Monomial m n)
    (hd : Disjoint x.1 y.1) :
    wordDigit i (joinWord x y) = wordDigit i x + wordDigit i y := by
  cases i with
  | inl j =>
    by_cases hj : j ∈ x.1
    · have hj' : j ∉ y.1 := Finset.disjoint_left.mp hd hj
      simp [wordDigit, joinWord, hj, hj']
    · simp [wordDigit, joinWord, hj]
  | inr j => rfl

private lemma wordDigit_le (a : Fin n → ℕ) (x : Monomial m n)
    (hx : ∀ j, x.2 j ≤ a j) (i : Fin m ⊕ Fin n) :
    wordDigit i x ≤ digitCap a i := by
  cases i with
  | inl j =>
    change (if j ∈ x.1 then 1 else 0) ≤ 1
    split <;> decide
  | inr j => exact hx j

private lemma pureEven_one_le (m : ℕ) (a : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i) (j : Fin n) :
    ∀ k, (pureEven m j 1).2 k ≤ a k := by
  intro k
  apply le_trans _ (ha k)
  simp only [pureEven, Pi.single_apply]
  split <;> simp

private lemma pureEven_sum (m : ℕ) (i : Fin n) (d : ℕ) :
    (∑ k, (pureEven m i d).2 k) = d := by
  simp [pureEven, Pi.single_apply]

private lemma append_lt {b p q d e : ℕ} (hp : p < q) (hd : d ≤ b) :
    (b + 1) * p + d < (b + 1) * q + e := by
  have h := Nat.mul_le_mul_left (b + 1) (Nat.succ_le_of_lt hp)
  rw [Nat.mul_succ] at h
  omega

private lemma append_inj {b p q d e : ℕ} (hd : d ≤ b) (he : e ≤ b)
    (h : (b + 1) * p + d = (b + 1) * q + e) :
    p = q ∧ d = e := by
  rcases lt_trichotomy p q with hp | hp | hp
  · exact ((append_lt (e := e) hp hd).ne h).elim
  · subst q
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · exact ((append_lt (e := d) hp he).ne h.symm).elim

private lemma chooseOn (m n : ℕ) (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i)
    (s : Finset (Fin m ⊕ Fin n)) :
    ∃ c : Monomial m n → ℕ,
      (∀ x y : Monomial m n, Disjoint x.1 y.1 → c (joinWord x y) = c x + c y) ∧
      (∀ i j, c (pureEven m i 1) < c (pureEven m j (a j + 1))) ∧
      (∀ x y : Monomial m n, (∀ i, x.2 i ≤ a i) → (∀ i, y.2 i ≤ a i) →
        c x = c y → ∀ i ∈ s, wordDigit i x = wordDigit i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun x => ∑ k, x.2 k, ?_, ?_, ?_⟩
    · intro x y _
      simp [joinWord, Finset.sum_add_distrib]
    · intro i j
      change (∑ k, (pureEven m i 1).2 k) <
        (∑ k, (pureEven m j (a j + 1)).2 k)
      rw [pureEven_sum, pureEven_sum]
      have hj := ha j
      omega
    · intro x y _ _ _ i hi
      simp at hi
  | @insert i s _ ih =>
    obtain ⟨c, hadd, hlt, hsep⟩ := ih
    refine ⟨fun x => (digitCap a i + 1) * c x + wordDigit i x, ?_, ?_, ?_⟩
    · intro x y hd
      change (digitCap a i + 1) * c (joinWord x y) + wordDigit i (joinWord x y) =
        ((digitCap a i + 1) * c x + wordDigit i x) +
        ((digitCap a i + 1) * c y + wordDigit i y)
      rw [hadd x y hd, wordDigit_add i x y hd, Nat.mul_add]
      ac_rfl
    · intro j k
      exact append_lt (hlt j k)
        (wordDigit_le a (pureEven m j 1) (pureEven_one_le m a ha j) i)
    · intro x y hx hy heq j hj
      obtain ⟨hxy, hi⟩ := append_inj
        (wordDigit_le a x hx i) (wordDigit_le a y hy i) heq
      rcases Finset.mem_insert.mp hj with hji | hjs
      · subst j
        exact hi
      · exact hsep x y hx hy hxy j hjs

/-- A positive weighting that distinguishes all words in the box and
makes a pair of even letters more expensive than any single one. -/
theorem choose (m n : ℕ) (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    ∃ c : Monomial m n → ℕ,
      (∀ x y : Monomial m n, Disjoint x.1 y.1 → c (joinWord x y) = c x + c y) ∧
      (∀ i j, c (pureEven m i 1) < c (pureEven m j (a j + 1))) ∧
      (∀ x y : Monomial m n, (∀ i, x.2 i ≤ a i) → (∀ i, y.2 i ≤ a i) →
        c x = c y → x = y) := by
  obtain ⟨c, hadd, hlt, hsep⟩ := chooseOn m n a ha Finset.univ
  refine ⟨c, hadd, hlt, ?_⟩
  intro x y hx hy hxy
  have hd (i : Fin m ⊕ Fin n) : wordDigit i x = wordDigit i y :=
    hsep x y hx hy hxy i (Finset.mem_univ i)
  apply Prod.ext
  · apply Finset.ext
    intro j
    have h := hd (.inl j)
    by_cases hjx : j ∈ x.1 <;> by_cases hjy : j ∈ y.1 <;>
      simp [wordDigit, hjx, hjy] at h ⊢
  · funext j
    exact hd (.inr j)

end RankCriteria.CupOrder

end
