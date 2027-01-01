-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LocalUnit

@[expose] public section
noncomputable section

namespace RankCriteria.LocalRemainder

open Module

variable {k C ι β : Type*} [Field k] [CommRing C] [Algebra k C] [Fintype ι] [Fintype β]

theorem invert (e : ι → C) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (ε : ι → C →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (hs : ∑ i, e i = 1)
    (l : β → ι) (hl : Function.Injective l)
    (v : C) (hv : ∀ i, i ∉ Set.range l → ε i v ≠ 0) :
    ∃ u, (1 - ∑ b, e (l b)) * (u*v - 1) = 0 := by
  classical
  have hlocal : ∀ i : ι, ∃ z : C, i ∉ Set.range l → e i * (v * z - 1) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range l
    · exact ⟨0, fun h => (h hi).elim⟩
    · obtain ⟨z, hz⟩ := LocalUnit.inverse (ε i) (e i) (he i) (hn i) v (hv i hi)
      exact ⟨z, fun _ => hz⟩
  choose z hz using hlocal
  let u : C := ∑ j, e j * z j
  have hproj (i : ι) : e i * u = e i * z i := by
    dsimp only [u]
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, he i]
    · intro j _ hji
      rw [← mul_assoc, ho i j (Ne.symm hji), zero_mul]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  refine ⟨u, ?_⟩
  have hzero (i : ι) :
      e i * ((1 - ∑ b, e (l b)) * (u * v - 1)) = 0 := by
    by_cases hi : i ∈ Set.range l
    · obtain ⟨b, rfl⟩ := hi
      have hsel : e (l b) * (∑ c, e (l c)) = e (l b) := by
        rw [Finset.mul_sum, Finset.sum_eq_single b]
        · exact he (l b)
        · intro c _ hcb
          exact ho (l b) (l c) (fun h => hcb (hl h.symm))
        · intro hb
          exact (hb (Finset.mem_univ b)).elim
      have hkill : e (l b) * (1 - ∑ c, e (l c)) = 0 := by
        rw [mul_sub, mul_one, hsel, sub_self]
      rw [← mul_assoc, hkill, zero_mul]
    · have hrest : e i * (u * v - 1) = 0 := by
        rw [mul_sub, ← mul_assoc, hproj i, mul_assoc, mul_comm (z i) v, ← mul_sub]
        exact hz i hi
      rw [mul_left_comm, hrest, mul_zero]
  calc
    _ = (∑ i, e i) * ((1 - ∑ b, e (l b)) * (u * v - 1)) := by
      rw [hs, one_mul]
    _ = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero (fun i _ => hzero i)

end RankCriteria.LocalRemainder

end
