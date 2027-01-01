-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicRecursion

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A correction in the kernel of the incoming differential changes
only the next lifting problem. -/
theorem sequence (D : End k V) (d : ℕ → End k V)
    (hsq : ∀ x, D (D x) = 0) (hc : ∀ n x, d n (D x) = D (d n x))
    (good : ℕ → V → Prop)
    (start : V) (hstart : good 0 start)
    (hfirst : ∃ y, good 1 y ∧ d 0 y = D start)
    (hstep : ∀ n x, good (n+1) x → d n (D x) = 0 →
      ∃ y z, good (n+1) y ∧ good (n+2) z ∧ d n y = d n x ∧ d (n+1) z = D y) :
    ∃ F : ℕ → V, F 0 = start ∧ (∀ n, good n (F n)) ∧
      ∀ n, d n (F (n+1)) = D (F n) := by
  let P : ℕ → Type _ := fun n =>
    {p : V × V // good n p.1 ∧ good (n+1) p.2 ∧ d n p.2 = D p.1}
  obtain ⟨y, hy, hdy⟩ := hfirst
  let base : P 0 := ⟨(start, y), hstart, hy, hdy⟩
  have next_exists : ∀ (n : ℕ) (p : P n),
      ∃ q : P (n+1), d n q.val.1 = D p.val.1 := by
    intro n p
    have hp : d n p.val.2 = D p.val.1 := p.property.2.2
    have hzero : d n (D p.val.2) = 0 := by
      rw [hc, hp, hsq]
    obtain ⟨u, v, hu, hv, hdu, hdv⟩ :=
      hstep n p.val.2 p.property.2.1 hzero
    exact ⟨⟨(u, v), hu, hv, hdv⟩, hdu.trans hp⟩
  let step : ∀ n, P n → P (n+1) :=
    fun n p => Classical.choose (next_exists n p)
  let pairs : (n : ℕ) → P n := Nat.rec (motive := P) base step
  refine ⟨fun n => (pairs n).val.1, rfl, ?_, ?_⟩
  · intro n
    exact (pairs n).property.1
  · intro n
    change d n (step n (pairs n)).val.1 = D (pairs n).val.1
    exact Classical.choose_spec (next_exists n (pairs n))

end RankCriteria.CyclicRecursion

end
