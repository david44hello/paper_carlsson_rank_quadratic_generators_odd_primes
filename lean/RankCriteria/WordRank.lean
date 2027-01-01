-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Greedy

@[expose] public section
noncomputable section

namespace RankCriteria.WordRank

open Module

open RankCriteria.Greedy
variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq α]

theorem bound [FiniteDimensional k V]
    (v : Finset α → V) (c : Finset α → ℕ) (hc : Function.Injective c)
    (F : Finset (Finset α)) (hr : ∀ A ∈ F, retained k v c A) :
    F.card ≤ finrank k V := by
  classical
  let w : ↥F → V := fun i => v i.val
  have hli : LinearIndependent k w := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let t := s.filter fun j => g j ≠ 0
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    obtain ⟨m, hm, hmax⟩ :=
      Finset.exists_max_image t (fun j => c j.val) ht
    obtain ⟨hms, hgm⟩ := Finset.mem_filter.mp hm
    let L : Submodule k V := lower (k := k) v c m.val
    have hrest : (∑ j ∈ s.erase m, g j • w j) ∈ L := by
      apply Submodule.sum_mem
      intro j hj
      obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
      by_cases hjg : g j = 0
      · rw [hjg, zero_smul]
        exact L.zero_mem
      have hjt : j ∈ t := Finset.mem_filter.mpr ⟨hjs, hjg⟩
      have hlt : c j.val < c m.val := by
        apply lt_of_le_of_ne (hmax j hjt)
        intro heq
        exact hne (Subtype.ext (hc heq))
      apply L.smul_mem
      change v j.val ∈ Submodule.span k {z | ∃ B, c B < c m.val ∧ z = v B}
      apply Submodule.subset_span
      exact ⟨j.val, hlt, rfl⟩
    have htotal : g m • w m + (∑ j ∈ s.erase m, g j • w j) ∈ L := by
      rw [Finset.add_sum_erase s (fun j => g j • w j) hms, hsum]
      exact L.zero_mem
    have hmem : g m • w m ∈ L := by
      simpa only [add_sub_cancel_right] using L.sub_mem htotal hrest
    have hw := L.smul_mem (g m)⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ hgm, one_smul] at hw
    exact hr m.val m.property hw
  simpa using hli.fintype_card_le_finrank

/-- Every nonempty bidegree has a retained representative. -/
theorem representative {β : Type*}
    (v : Finset α → V) (c : Finset α → ℕ)
    (d : Finset α → β) (π : β → End k V)
    (hs : ∀ A, π (d A) (v A) = v A)
    (hz : ∀ b A, b ≠ d A → π b (v A) = 0)
    (A : Finset α) (hA : v A ≠ 0) :
    ∃ B, d B = d A ∧ retained k v c B := by
  classical
  let P : ℕ → Prop := fun n => ∃ B, c B = n ∧ d B = d A ∧ v B ≠ 0
  have hP : ∃ n, P n := ⟨c A, A, rfl, rfl, hA⟩
  obtain ⟨B, hcB, hdB, hB⟩ := Nat.find_spec hP
  refine ⟨B, hdB, ?_⟩
  unfold retained
  intro hmem
  have hle : lower (k := k) v c B ≤ LinearMap.ker (π (d A)) := by
    unfold lower
    apply Submodule.span_le.mpr
    rintro z ⟨C, hC, rfl⟩
    apply LinearMap.mem_ker.mpr
    by_cases hdC : d A = d C
    · have hvC : v C = 0 := by
        by_contra hne
        have hmin : Nat.find hP ≤ c C :=
          Nat.find_min' hP ⟨C, rfl, hdC.symm, hne⟩
        rw [← hcB] at hmin
        exact (not_lt_of_ge hmin) hC
      rw [hvC, map_zero]
    · exact hz (d A) C hdC
  have hzero : π (d A) (v B) = 0 :=
    LinearMap.mem_ker.mp (hle hmem)
  rw [← hdB, hs B] at hzero
  exact hB hzero

end RankCriteria.WordRank

end
