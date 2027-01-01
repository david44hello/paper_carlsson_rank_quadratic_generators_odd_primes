-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicExtension

open Module

variable {k X H : Type*} [Field k] [Fintype X]

theorem extend (w : X → H) (D : End k (X → k))
    (hD : ∀ f : X → k, ∀ x, (∀ y, w y = w x → f y = 0) → D f x = 0)
    (P : H → Prop) (b : X → k)
    (hb : ∀ x, b x ≠ 0 → P (w x)) (hr : b ∈ LinearMap.range D) :
    ∃ z : X → k, D z = b ∧ ∀ x, z x ≠ 0 → P (w x) := by
  classical
  obtain ⟨f, hf⟩ := hr
  let z : X → k := fun x => if P (w x) then f x else 0
  refine ⟨z, ?_, ?_⟩
  · funext x
    by_cases hx : P (w x)
    · have h : D (z - f) x = 0 := by
        apply hD
        intro y hy
        simp [z, hy, hx]
      rw [map_sub, Pi.sub_apply, hf] at h
      exact sub_eq_zero.mp h
    · have hz : D z x = 0 := by
        apply hD
        intro y hy
        simp [z, hy, hx]
      have hbx : b x = 0 := by
        by_contra hne
        exact hx (hb x hne)
      exact hz.trans hbx.symm
  · intro x hx
    by_contra hp
    exact hx (by simp [z, hp])

end RankCriteria.CyclicExtension

end
