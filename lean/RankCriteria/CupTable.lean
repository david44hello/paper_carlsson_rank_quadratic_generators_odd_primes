-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.CupOverflow

@[expose] public section
noncomputable section

namespace RankCriteria.CupTable

open Module

open CupData Weight
variable {k V : Type*} [Field k] [Ring V] [Algebra k V]
    {m n : ℕ}

private lemma mem_divisors_iff (x y : Monomial m n) :
    y ∈ divisors x ↔ y.1 ⊆ x.1 ∧ ∀ i, y.2 i ≤ x.2 i := by
  rcases y with ⟨s, f⟩
  change (s, f) ∈ x.1.powerset ×ˢ
    (Fintype.piFinset (fun i : Fin n => Finset.range (x.2 i + 1))) ↔
    s ⊆ x.1 ∧ ∀ i, f i ≤ x.2 i
  rw [Finset.mem_product, Finset.mem_powerset, Fintype.mem_piFinset]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma join_overflow (x y z : Monomial m n)
    (hy : y ∈ divisors x) (hz : z ∈ divisors x)
    (hj : joinWord y z ∉ divisors x) :
    ∃ i, 0 < x.2 i ∧ x.2 i < (joinWord y z).2 i := by
  obtain ⟨hys, hye⟩ := (mem_divisors_iff x y).mp hy
  obtain ⟨hzs, hze⟩ := (mem_divisors_iff x z).mp hz
  have hs : (joinWord y z).1 ⊆ x.1 := by
    change y.1 ∪ z.1 ⊆ x.1
    intro j h
    rcases Finset.mem_union.mp h with h | h
    · exact hys h
    · exact hzs h
  have hn : ¬ ∀ i, (joinWord y z).2 i ≤ x.2 i := by
    intro he
    exact hj ((mem_divisors_iff x (joinWord y z)).mpr ⟨hs, he⟩)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hlt : x.2 i < (joinWord y z).2 i := lt_of_not_ge hi
  refine ⟨i, ?_, hlt⟩
  change x.2 i < y.2 i + z.2 i at hlt
  have hyi := hye i
  have hzi := hze i
  omega

theorem product (v : Monomial m n → V)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → v x * v y = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 →
      v x * v y = ((-1 : k)^crossings x.1 y.1) • v (joinWord x y))
    (x : Monomial m n) (hz : ∀ i, 0 < x.2 i → v (pureEven m i (x.2 i+1)) = 0)
    (y z : Monomial m n) (hy : y ∈ divisors x) (hzz : z ∈ divisors x) :
    v y * v z = if Disjoint y.1 z.1 ∧ joinWord y z ∈ divisors x
        then ((-1 : k)^crossings y.1 z.1) • v (joinWord y z) else 0 := by
  classical
  by_cases hd : Disjoint y.1 z.1
  · rw [hprod y z hd]
    by_cases hj : joinWord y z ∈ divisors x
    · rw [if_pos ⟨hd, hj⟩]
    · have hv : v (joinWord y z) = 0 := by
        refine CupOverflow.truncate v (fun w => Algebra.lmul k V (v w))
          ?_ ?_ x (joinWord y z) hz (join_overflow x y z hy hzz hj)
        · intro a b hab
          exact hzero a b hab
        · intro a b hab
          refine ⟨(-1 : k) ^ crossings a.1 b.1, ?_, ?_⟩
          · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
          · exact hprod a b hab
      simp [hj, hv]
  · simp [hd, hzero y z hd]

end RankCriteria.CupTable

end
