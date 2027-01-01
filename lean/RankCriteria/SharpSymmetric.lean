-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.SharpSymmetric

open Module

variable (k : Type*) [Field k]

theorem tensor (m : ℕ) (h2 : (2 : k) ≠ 0) :
    let U := Fin m → k
    ∃ S : U →ₗ[k] U →ₗ[k] (Fin m → Fin m → k),
      (∀ u v, S u v = S v u) ∧ ∀ u v, S u v = 0 → u = 0 ∨ v = 0 := by
  intro U
  let S : U →ₗ[k] U →ₗ[k] (Fin m → Fin m → k) :=
    { toFun := fun u =>
        { toFun := fun v i j => u i * v j + v i * u j
          map_add' := by
            intro v w
            funext i j
            change u i * (v j + w j) + (v i + w i) * u j =
              (u i * v j + v i * u j) + (u i * w j + w i * u j)
            ring
          map_smul' := by
            intro a v
            funext i j
            change u i * (a * v j) + (a * v i) * u j =
              a * (u i * v j + v i * u j)
            ring }
      map_add' := by
        intro u w
        apply LinearMap.ext
        intro v
        funext i j
        change (u i + w i) * v j + v i * (u j + w j) =
          (u i * v j + v i * u j) + (w i * v j + v i * w j)
        ring
      map_smul' := by
        intro a u
        apply LinearMap.ext
        intro v
        funext i j
        change (a * u i) * v j + v i * (a * u j) =
          a * (u i * v j + v i * u j)
        ring }
  refine ⟨S, ?_, ?_⟩
  · intro u v
    funext i j
    exact add_comm (u i * v j) (v i * u j)
  · intro u v h
    by_cases hu : u = 0
    · exact Or.inl hu
    right
    obtain ⟨i, hi⟩ : ∃ i : Fin m, u i ≠ 0 := by
      by_contra hnone
      apply hu
      funext i
      by_contra hne
      exact hnone ⟨i, hne⟩
    have hentry (p q : Fin m) : u p * v q + v p * u q = 0 :=
      congrFun (congrFun h p) q
    have hv : v i = 0 := by
      have hz : (2 : k) * (u i * v i) = 0 := by
        calc
          (2 : k) * (u i * v i) = u i * v i + v i * u i := by ring
          _ = 0 := hentry i i
      have hz' : u i * v i = 0 := (mul_eq_zero.mp hz).resolve_left h2
      exact (mul_eq_zero.mp hz').resolve_left hi
    funext j
    have hij := hentry i j
    rw [hv, zero_mul, add_zero] at hij
    exact (mul_eq_zero.mp hij).resolve_left hi

end RankCriteria.SharpSymmetric

end
