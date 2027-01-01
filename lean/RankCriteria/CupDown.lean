-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupData

@[expose] public section
noncomputable section

namespace RankCriteria.CupDown

open Module

open CupData Weight
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ}

theorem closed (v : Monomial m n → V) (mul : Monomial m n → End k V)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → mul x (v y) = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ t : k, t ≠ 0 ∧ mul x (v y) = t • v (joinWord x y))
    (c : Monomial m n → ℕ)
    (hc : ∀ x y : Monomial m n, Disjoint x.1 y.1 → c (joinWord x y) = c x + c y)
    (x : Monomial m n) (hx : keep k v c x) :
    ∀ y ∈ divisors x, keep k v c y := by
  intro y hy
  change y ∈ x.1.powerset ×ˢ
    (Fintype.piFinset (fun i : Fin n => Finset.range (x.2 i + 1))) at hy
  rw [Finset.mem_product, Finset.mem_powerset, Fintype.mem_piFinset] at hy
  have hsub : y.1 ⊆ x.1 := hy.1
  have hle : ∀ i, y.2 i ≤ x.2 i := by
    intro i
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (hy.2 i))
  let d : Monomial m n := (x.1 \ y.1, fun i => x.2 i - y.2 i)
  have hdis : Disjoint d.1 y.1 := by
    change Disjoint (x.1 \ y.1) y.1
    apply Finset.disjoint_left.mpr
    intro i hi
    exact (Finset.mem_sdiff.mp hi).2
  have hjoin : joinWord d y = x := by
    apply Prod.ext
    · change (x.1 \ y.1) ∪ y.1 = x.1
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨hi, _⟩ | hi)
        · exact hi
        · exact hsub hi
      · intro hi
        by_cases hiy : i ∈ y.1
        · exact Or.inr hiy
        · exact Or.inl ⟨hi, hiy⟩
    · funext i
      change x.2 i - y.2 i + y.2 i = x.2 i
      exact Nat.sub_add_cancel (hle i)
  have hcx : c x = c d + c y := by
    simpa only [hjoin] using hc d y hdis
  let S : Submodule k V :=
    Submodule.span k {z | ∃ w, c w < c x ∧ z = v w}
  have hmap : Submodule.span k {z | ∃ w, c w < c y ∧ z = v w} ≤
      S.comap (mul d) := by
    apply Submodule.span_le.mpr
    rintro z ⟨w, hw, rfl⟩
    change mul d (v w) ∈ S
    by_cases hdw : Disjoint d.1 w.1
    · obtain ⟨t, _, ht⟩ := hprod d w hdw
      rw [ht]
      apply S.smul_mem
      apply Submodule.subset_span
      refine ⟨joinWord d w, ?_, rfl⟩
      rw [hc d w hdw, hcx]
      omega
    · rw [hzero d w hdw]
      exact S.zero_mem
  unfold keep at hx ⊢
  intro hy'
  apply hx
  have hm : mul d (v y) ∈ S := hmap hy'
  obtain ⟨t, ht, htprod⟩ := hprod d y hdis
  rw [htprod, hjoin] at hm
  have hv := S.smul_mem t⁻¹ hm
  rw [← mul_smul, inv_mul_cancel₀ ht, one_smul] at hv
  exact hv

end RankCriteria.CupDown

end
