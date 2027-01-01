-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitMarker

open Module

variable {k X A : Type*} [Field k] [Fintype X]

theorem mark (p : ℕ) (hp : 2 ≤ p) (τ : Equiv.Perm X) (ht : τ ^ p = 1)
    (pureRow : A → X) (hfix : ∀ a, τ (pureRow a) = pureRow a)
    (hfree : ∀ x, x ∉ Set.range pureRow →
      Set.InjOn (fun j : ℕ => (τ^j) x) (Finset.range p : Set ℕ)) :
    ∃ m : X → k, ∀ x, x ∉ Set.range pureRow → (∑ j ∈ Finset.range p, m ((τ^j) x)) = 1 := by
  classical
  letI : LinearOrder X :=
    LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  have hpos : 0 < p := by omega
  have hpow (n : ℕ) : τ ^ (n % p) = τ ^ n := by
    calc
      τ ^ (n % p) = τ ^ (n % p) * (τ ^ p) ^ (n / p) := by
        rw [ht, one_pow, mul_one]
      _ = τ ^ n := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  let orbit : X → Finset X :=
    fun x => (Finset.range p).image (fun j : ℕ => (τ ^ j) x)
  have hne (x : X) : (orbit x).Nonempty := by
    refine ⟨(τ ^ (0 : ℕ)) x, ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hpos, rfl⟩
  have hsub (x : X) (j : ℕ) : orbit ((τ ^ j) x) ⊆ orbit x := by
    intro y hy
    unfold orbit at hy ⊢
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr
      ⟨(i + j) % p, Finset.mem_range.mpr (Nat.mod_lt _ hpos), ?_⟩
    rw [hpow, pow_add]
    rfl
  have horbit (x : X) (j : ℕ) (hj : j ∈ Finset.range p) :
      orbit ((τ ^ j) x) = orbit x := by
    have hback : (τ ^ (p - j)) ((τ ^ j) x) = x := by
      change (τ ^ (p - j) * τ ^ j) x = x
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hj)), ht]
      rfl
    have hrev := hsub ((τ ^ j) x) (p - j)
    rw [hback] at hrev
    exact Finset.ext fun y => ⟨fun hy => hsub x j hy, fun hy => hrev hy⟩
  let least : X → X := fun x => (orbit x).min' (hne x)
  have hmin (s t : Finset X) (hs : s.Nonempty) (ht' : t.Nonempty)
      (he : s = t) : s.min' hs = t.min' ht' := by
    subst t
    rfl
  have hleast (x : X) (j : ℕ) (hj : j ∈ Finset.range p) :
      least ((τ ^ j) x) = least x := by
    exact hmin _ _ (hne ((τ ^ j) x)) (hne x) (horbit x j hj)
  refine ⟨fun y => if y = least y then 1 else 0, ?_⟩
  intro x hx
  have hmem : least x ∈ orbit x := Finset.min'_mem _ (hne x)
  unfold orbit at hmem
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hmem
  rw [Finset.sum_eq_single_of_mem j hj]
  · exact if_pos (hjx.trans (hleast x j hj).symm)
  · intro i hi hij
    apply if_neg
    intro he
    apply hij
    exact hfree x hx hi hj (he.trans ((hleast x i hi).trans hjx.symm))

end RankCriteria.OrbitMarker

end
