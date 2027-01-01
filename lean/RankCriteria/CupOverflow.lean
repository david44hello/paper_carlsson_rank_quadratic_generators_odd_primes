-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupData

@[expose] public section
noncomputable section

namespace RankCriteria.CupOverflow

open Module

open CupData Weight
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ}

theorem truncate (v : Monomial m n → V) (mul : Monomial m n → End k V)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → mul x (v y) = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ t : k, t ≠ 0 ∧ mul x (v y) = t • v (joinWord x y))
    (x z : Monomial m n)
    (hz : ∀ i, 0 < x.2 i → v (pureEven m i (x.2 i+1)) = 0)
    (ho : ∃ i, 0 < x.2 i ∧ x.2 i < z.2 i) :
    v z = 0 := by
  obtain ⟨i, hi, hlt⟩ := ho
  let p : Monomial m n := pureEven m i (x.2 i + 1)
  let y : Monomial m n := (z.1, fun j => z.2 j - p.2 j)
  have hle : ∀ j, p.2 j ≤ z.2 j := by
    intro j
    by_cases h : j = i
    · subst j
      simpa [p, pureEven] using Nat.succ_le_of_lt hlt
    · simp [p, pureEven, Pi.single_eq_of_ne h]
  have heq : joinWord y p = z := by
    apply Prod.ext
    · simp [joinWord, y, p, pureEven]
    · funext j
      exact Nat.sub_add_cancel (hle j)
  have hd : Disjoint y.1 p.1 := by
    simp [p, pureEven]
  obtain ⟨t, ht, hp⟩ := hprod y p hd
  have hpzero : v p = 0 := hz i hi
  rw [hpzero, map_zero, heq] at hp
  exact (smul_eq_zero.mp hp.symm).resolve_left ht

end RankCriteria.CupOverflow

end
