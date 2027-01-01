-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.HomogeneousWords

open Module

open MvPolynomial
variable {k ι : Type*} [Field k]

private lemma exists_word (k : Type*) [Field k] (d : ι →₀ ℕ) :
    ∃ l : List ι, l.length = d.degree ∧
      (l.map (X (R := k))).prod = monomial d (1 : k) := by
  classical
  refine Finsupp.induction d ?_ ?_
  · refine ⟨[], by simp, ?_⟩
    change (1 : MvPolynomial ι k) = C (1 : k)
    exact (map_one C).symm
  · intro a b f _ _ ih
    obtain ⟨l, hl, hw⟩ := ih
    refine ⟨List.replicate b a ++ l, ?_, ?_⟩
    · simp [hl, Finsupp.degree_single, add_comm]
    · simp only [List.map_append, List.map_replicate, List.prod_append,
        List.prod_replicate, hw, X_pow_eq_monomial, monomial_mul,
        one_mul, add_comm]

private lemma weight_eq_degree (d : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) d = d.degree := by
  classical
  refine Finsupp.induction d ?_ ?_
  · simp
  · intro a b f _ _ ih
    simp [Finsupp.weight_single, Finsupp.degree_single, ih]

theorem span (r : ℕ) (S : Submodule k (MvPolynomial ι k))
    (h : ∀ l : List ι, l.length = r → (l.map (X (R := k))).prod ∈ S) :
    homogeneousSubmodule ι k r ≤ S := by
  classical
  intro p hp
  rw [mem_homogeneousSubmodule] at hp
  rw [p.as_sum]
  refine Submodule.sum_mem S ?_
  intro d hd
  have hdeg : d.degree = r := by
    rw [← weight_eq_degree]
    apply hp
    exact MvPolynomial.mem_support_iff.mp hd
  obtain ⟨l, hl, hw⟩ := exists_word k d
  have hm : monomial d (1 : k) ∈ S := by
    rw [← hw]
    exact h l (hl.trans hdeg)
  have hmon (c : k) : monomial d c ∈ S := by
    have hc := S.smul_mem c hm
    rw [← map_smul, smul_eq_mul, mul_one] at hc
    exact hc
  exact hmon (p.coeff d)

end RankCriteria.HomogeneousWords

end
