-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.LiftNilpotent

open Module

variable {k T C ι : Type*} [Field k] [CommRing T] [Algebra k T]
    [CommRing C] [Algebra k C]

theorem lift (π : T →ₐ[k] C) (x : T) (hn : IsNilpotent x)
    (hk : ∀ y : T, π y = 0 → ∃ z, y = x*z)
    (S : Submodule k T) (hs : ∀ s ∈ S, x*s ∈ S)
    [Fintype ι] (e : ι → T) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (hp : ∀ y : T, ∃ v ∈ S, ∀ i, π (e i * v) = π (e i * y)) :
    ∀ y : T, ∃ v ∈ S, ∀ i, e i * v = e i * y := by
  classical
  have hE : ∀ i, e i * (∑ j, e j) = e i := by
    intro i
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact he i
    · intro j _ hji
      exact ho i j hji.symm
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have aux : ∀ n : ℕ, ∀ y : T, ∃ v ∈ S, ∃ z : T,
      ∀ i, e i * (y - v) = x ^ n * (e i * z) := by
    intro n
    induction n with
    | zero =>
      intro y
      refine ⟨0, S.zero_mem, y, ?_⟩
      intro i
      simp
    | succ n ih =>
      intro y
      obtain ⟨v, hv, hvπ⟩ := hp y
      have hzero : π ((∑ j, e j) * (y - v)) = 0 := by
        rw [Finset.sum_mul, map_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [mul_sub, map_sub, hvπ j, sub_self]
      obtain ⟨z, hz⟩ := hk _ hzero
      obtain ⟨w, hw, u, hu⟩ := ih z
      refine ⟨v + x * w, S.add_mem hv (hs w hw), u, ?_⟩
      intro i
      have hi : e i * (y - v) = x * (e i * z) := by
        calc
          e i * (y - v) = e i * ((∑ j, e j) * (y - v)) := by
            rw [← mul_assoc, hE i]
          _ = e i * (x * z) := by rw [hz]
          _ = x * (e i * z) := mul_left_comm _ _ _
      calc
        e i * (y - (v + x * w)) =
            e i * (y - v) - x * (e i * w) := by ring
        _ = x * (e i * (z - w)) := by
          rw [hi, mul_sub, mul_sub]
        _ = x ^ (n + 1) * (e i * u) := by
          rw [hu i, pow_succ]
          ring
  obtain ⟨n, hn'⟩ := hn
  intro y
  obtain ⟨v, hv, z, hz⟩ := aux n y
  refine ⟨v, hv, ?_⟩
  intro i
  have h := hz i
  rw [hn', zero_mul, mul_sub] at h
  exact (sub_eq_zero.mp h).symm

end RankCriteria.LiftNilpotent

end
