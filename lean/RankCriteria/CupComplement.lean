-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupData

@[expose] public section
noncomputable section

namespace RankCriteria.CupComplement

open Module

open CupData Weight
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ}

private lemma mem_divisors_iff (x y : Monomial m n) :
    y ∈ divisors x ↔ y.1 ⊆ x.1 ∧ ∀ i, y.2 i ≤ x.2 i := by
  change y ∈ (x.1.powerset ×ˢ
    Fintype.piFinset (fun i : Fin n => Finset.range (x.2 i + 1))) ↔ _
  rw [Finset.mem_product, Finset.mem_powerset, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hs, he⟩
    exact ⟨hs, fun i => Nat.le_of_lt_succ (Finset.mem_range.mp (he i))⟩
  · rintro ⟨hs, he⟩
    exact ⟨hs, fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (he i))⟩

private lemma cost_join (P : ℕ) (a : Fin n → ℕ) (c y : Monomial m n)
    (hd : Disjoint c.1 y.1) :
    cost P a c + cost P a y = cost P a (joinWord c y) := by
  simp only [cost, joinWord, Finset.card_union_of_disjoint hd, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]
  <;> ac_rfl

private lemma cost_lt_of_divisor (P : ℕ) (hP : 0 < P) (a : Fin n → ℕ)
    (z y : Monomial m n) (hs : z.1 ⊆ y.1) (he : ∀ i, z.2 i ≤ y.2 i)
    (hu : ∀ i, z.2 i < y.2 i → 0 < u P (a i)) (hne : z ≠ y) :
    cost P a z < cost P a y := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      z.2 i * u P (a i) ≤ y.2 i * u P (a i) :=
    fun i _ => Nat.mul_le_mul_right _ (he i)
  unfold cost
  by_cases hodd : z.1 = y.1
  · have hex : ∃ i, z.2 i < y.2 i := by
      by_contra hn
      apply hne
      refine Prod.ext hodd (funext fun i => ?_)
      exact le_antisymm (he i) (le_of_not_gt (fun hi => hn ⟨i, hi⟩))
    obtain ⟨i, hi⟩ := hex
    have hsum : (∑ j, z.2 j * u P (a j)) < ∑ j, y.2 j * u P (a j) := by
      exact Finset.sum_lt_sum hterm
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right hi (hu i hi)⟩
    rw [hodd]
    exact add_lt_add_of_le_of_lt le_rfl hsum
  · have hstrict : z.1 ⊂ y.1 := by
      refine ⟨hs, fun h => hodd ?_⟩
      exact Finset.ext fun i => ⟨fun hi => hs hi, fun hi => h hi⟩
    have hcard : z.1.card * P < y.1.card * P :=
      mul_lt_mul_of_pos_right (Finset.card_lt_card hstrict) hP
    exact add_lt_add_of_lt_of_le hcard (Finset.sum_le_sum hterm)

/-- The complement sends a divisor to the top word. A different divisor
either repeats an odd letter, exceeds an even cap, or costs less. -/
theorem split (P : ℕ) (hP : 0 < P) (a : Fin n → ℕ) (x y : Monomial m n)
    (hy : y ∈ divisors x)
    (hu : ∀ i, 0 < x.2 i → 0 < u P (a i)) :
    ∃ c : Monomial m n, c ∈ divisors x ∧ Disjoint c.1 y.1 ∧ joinWord c y = x ∧
      cost P a c + cost P a y = cost P a x ∧
      ∀ z ∈ divisors x, z ≠ y → Disjoint c.1 z.1 →
        (∃ i, 0 < x.2 i ∧ x.2 i < (joinWord c z).2 i) ∨ cost P a z < cost P a y := by
  obtain ⟨hy₁, hy₂⟩ := (mem_divisors_iff x y).mp hy
  let c : Monomial m n := (x.1 \ y.1, x.2 - y.2)
  have hc : c ∈ divisors x := by
    refine (mem_divisors_iff x c).mpr ⟨?_, ?_⟩
    · intro i hi
      change i ∈ x.1 \ y.1 at hi
      exact (Finset.mem_sdiff.mp hi).1
    · intro i
      exact Nat.sub_le (x.2 i) (y.2 i)
  have hd : Disjoint c.1 y.1 := by
    rw [Finset.disjoint_left]
    intro i hi
    change i ∈ x.1 \ y.1 at hi
    exact (Finset.mem_sdiff.mp hi).2
  have hjoin : joinWord c y = x := by
    apply Prod.ext
    · change (x.1 \ y.1) ∪ y.1 = x.1
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨hi, _⟩ | hi)
        · exact hi
        · exact hy₁ hi
      · intro hi
        by_cases h : i ∈ y.1
        · exact Or.inr h
        · exact Or.inl ⟨hi, h⟩
    · funext i
      change x.2 i - y.2 i + y.2 i = x.2 i
      exact Nat.sub_add_cancel (hy₂ i)
  have hcost : cost P a c + cost P a y = cost P a x := by
    rw [cost_join P a c y hd, hjoin]
  refine ⟨c, hc, hd, hjoin, hcost, ?_⟩
  intro z hz hne hdis
  obtain ⟨hz₁, hz₂⟩ := (mem_divisors_iff x z).mp hz
  have hs : z.1 ⊆ y.1 := by
    intro i hi
    by_contra hn
    have hic : i ∈ c.1 := by
      change i ∈ x.1 \ y.1
      exact Finset.mem_sdiff.mpr ⟨hz₁ hi, hn⟩
    exact Finset.disjoint_left.mp hdis hic hi
  by_cases he : ∀ i, z.2 i ≤ y.2 i
  · right
    refine cost_lt_of_divisor P hP a z y hs he ?_ hne
    intro i hi
    apply hu i
    have h := hy₂ i
    omega
  · left
    obtain ⟨i, hi⟩ := not_forall.mp he
    refine ⟨i, ?_, ?_⟩
    · have h := hz₂ i
      omega
    · change x.2 i < x.2 i - y.2 i + z.2 i
      have h := hy₂ i
      omega

end RankCriteria.CupComplement

end
