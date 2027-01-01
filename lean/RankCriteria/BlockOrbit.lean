-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.BlockOrbit

open Module

open Equiv
variable {s : ℕ}

def blocks (P : ℕ) (s : ℕ) : Subgroup (Perm (Fin s)) where
  carrier := {σ | ∀ i, (σ i).val / P = i.val / P}
  one_mem' := by intro i; rfl
  mul_mem' := by
    intro a b ha hb i
    exact (ha (b i)).trans (hb i)
  inv_mem' := by
    intro a ha i
    simpa using (ha (a⁻¹ i)).symm

/-- A permutation preserving each block of at most P indices cannot have
prime order P+1. -/
theorem unit (P : ℕ) (hp : Nat.Prime (P+1)) (s : ℕ) :
    ¬ (P+1) ∣ Nat.card (blocks P s) := by
  intro hd
  haveI : Fact (P+1).Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' (P+1) hd
  have hp' : 0 < P := by have := hp.two_le; omega
  have hpow : σ.val ^ (P+1) = 1 := by
    rw [← hσ, ← Subgroup.coe_pow, pow_orderOf_eq_one]
    rfl
  have fix (i : Fin s) : σ.val i = i := by
    have hper : Function.IsPeriodicPt σ.val (P+1) i := by
      change (σ.val : Fin s → Fin s)^[P+1] i = i
      rw [← Perm.coe_pow, hpow]
      rfl
    rcases (Nat.dvd_prime hp).mp hper.minimalPeriod_dvd with hm | hm
    · exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp hm
    let a := fun j : Fin (P+1) => (σ.val ^ j.val) i
    have hb (j : Fin (P+1)) : (a j).val / P = i.val / P :=
      (blocks P s).pow_mem σ.property j.val i
    let f := fun j : Fin (P+1) => (⟨(a j).val % P,Nat.mod_lt _ hp'⟩ : Fin P)
    have hf : Function.Injective f := by
      intro j l he
      have he' : (a j).val % P = (a l).val % P := congrArg Fin.val he
      have hv : a j = a l := by
        apply Fin.ext
        calc
          _ = (a j).val % P + P*((a j).val / P) := (Nat.mod_add_div _ _).symm
          _ = _ := by rw [he', hb j, ← hb l, Nat.mod_add_div]
      apply Fin.ext
      simp only [a,Perm.coe_pow] at hv
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (f := σ.val) (x := i) (hm.symm ▸ j.isLt) (hm.symm ▸ l.isLt)).mp hv
    have hcard := Fintype.card_le_of_injective f hf
    simp at hcard
  have he : σ = 1 := Subtype.ext (Equiv.ext fix)
  rw [he, orderOf_one] at hσ
  omega

end RankCriteria.BlockOrbit

end
