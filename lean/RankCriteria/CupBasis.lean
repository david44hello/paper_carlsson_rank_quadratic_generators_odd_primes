-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupData

@[expose] public section
noncomputable section

namespace RankCriteria.CupBasis

open Module

open CupData Weight
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ}

private lemma retained_span (v : Monomial m n → V)
    (c : Monomial m n → ℕ) (B : Finset (Monomial m n))
    (hB : ∀ x, x ∈ B ↔ keep k v c x)
    (hgen : Submodule.span k (Set.range v) = ⊤) :
    Submodule.span k (v '' (B : Set (Monomial m n))) = ⊤ := by
  classical
  let L := Submodule.span k (v '' (B : Set (Monomial m n)))
  have hall : ∀ x, v x ∈ L := by
    intro x
    refine (measure c).wf.induction (C := fun y => v y ∈ L) x ?_
    intro y ih
    by_cases hy : keep k v c y
    · apply Submodule.subset_span
      exact ⟨y, (hB y).mpr hy, rfl⟩
    · unfold keep at hy
      have hle : Submodule.span k {z | ∃ w, c w < c y ∧ z = v w} ≤ L := by
        refine Submodule.span_le.mpr ?_
        rintro z ⟨w, hw, rfl⟩
        exact ih w hw
      exact hle (not_not.mp hy)
  have hle : Submodule.span k (Set.range v) ≤ L := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨x, rfl⟩
    exact hall x
  rw [hgen] at hle
  exact top_unique hle

private lemma retained_independent (v : Monomial m n → V)
    (c : Monomial m n → ℕ) (a : Fin n → ℕ)
    (B : Finset (Monomial m n))
    (hB : ∀ x, x ∈ B ↔ keep k v c x)
    (hi : ∀ x y : Monomial m n, (∀ i, x.2 i ≤ a i) → (∀ i, y.2 i ≤ a i) →
        c x = c y → x = y)
    (hc : ∀ x, keep k v c x → ∀ i, x.2 i ≤ a i) :
    LinearIndependent k (fun x : ↥B => v x.val) := by
  classical
  have hkeep : ∀ x : ↥B, keep k v c x.val :=
    fun x => (hB x.val).mp x.property
  rw [linearIndependent_iff']
  intro s f hsum i his
  by_contra hfi
  let t := s.filter (fun j => f j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨his, hfi⟩⟩
  obtain ⟨b, hbt, hmax⟩ :=
    Finset.exists_max_image t (fun j => c j.val) ht
  have hbs : b ∈ s := (Finset.mem_filter.mp hbt).1
  have hfb : f b ≠ 0 := (Finset.mem_filter.mp hbt).2
  let L := Submodule.span k {z | ∃ y, c y < c b.val ∧ z = v y}
  have hrest : (∑ j ∈ s.erase b, f j • v j.val) ∈ L := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨hjb, hjs⟩ := Finset.mem_erase.mp hj
    by_cases hfj : f j = 0
    · rw [hfj, zero_smul]
      exact L.zero_mem
    have hjt : j ∈ t := Finset.mem_filter.mpr ⟨hjs, hfj⟩
    have hle : c j.val ≤ c b.val := hmax j hjt
    have hne : c j.val ≠ c b.val := by
      intro he
      apply hjb
      exact Subtype.ext (hi j.val b.val (hc _ (hkeep j)) (hc _ (hkeep b)) he)
    have hlt : c j.val < c b.val := lt_of_le_of_ne hle hne
    apply L.smul_mem
    apply Submodule.subset_span
    exact ⟨j.val, hlt, rfl⟩
  have he : f b • v b.val + (∑ j ∈ s.erase b, f j • v j.val) = 0 :=
    (Finset.add_sum_erase s (fun j => f j • v j.val) hbs).trans hsum
  have hterm := L.sub_mem L.zero_mem hrest
  rw [← he, add_sub_cancel_right] at hterm
  have hv := L.smul_mem (f b)⁻¹ hterm
  rw [smul_smul, inv_mul_cancel₀ hfb, one_smul] at hv
  exact (hkeep b) hv

theorem basis [FiniteDimensional k V] (v : Monomial m n → V)
    (c : Monomial m n → ℕ) (a : Fin n → ℕ)
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (hi : ∀ x y : Monomial m n, (∀ i, x.2 i ≤ a i) → (∀ i, y.2 i ≤ a i) →
        c x = c y → x = y)
    (hc : ∀ x, keep k v c x → ∀ i, x.2 i ≤ a i) :
    ∃ B : Finset (Monomial m n), (∀ x, x ∈ B ↔ keep k v c x) ∧
      Submodule.span k (v '' (B : Set (Monomial m n))) = ⊤ ∧
      B.card = finrank k V ∧ LinearIndependent k (fun x : ↥B => v x.val) := by
  classical
  let B := (divisors ((Finset.univ, a) : Monomial m n)).filter (keep k v c)
  have hB : ∀ x, x ∈ B ↔ keep k v c x := by
    intro x
    simp only [B, Finset.mem_filter]
    refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
    unfold divisors
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hc x hx i))
  have hspan := retained_span v c B hB hgen
  have hli := retained_independent v c a B hB hi hc
  refine ⟨B, hB, hspan, ?_, hli⟩
  have hrange : Set.range (fun x : ↥B => v x.val) =
      v '' (B : Set (Monomial m n)) := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have htop : Submodule.span k (Set.range (fun x : ↥B => v x.val)) = ⊤ := by
    rw [hrange, hspan]
  let b : Basis (↥B) k V := Basis.mk hli (le_of_eq htop.symm)
  simpa only [Fintype.card_coe] using (finrank_eq_card_basis b).symm

end RankCriteria.CupBasis

end
