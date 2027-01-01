-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpData
public import RankCriteria.MaxRank

@[expose] public section
noncomputable section

namespace RankCriteria.SharpSelection

open Module

open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]

private theorem exists_max_rank (S : Submodule k (D →ₗ[k] Dual k D)) :
    ∃ u : D, ∀ v, finrank k (values S v) ≤ finrank k (values S u) := by
  classical
  let ranks := (Finset.range (finrank k (Dual k D) + 1)).filter
    (fun n => ∃ x : D, finrank k (values S x) = n)
  have hm : ∀ x : D, finrank k (values S x) ∈ ranks := by
    intro x
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Submodule.finrank_le (values S x))), x, rfl⟩
  have hne : ranks.Nonempty := ⟨_, hm 0⟩
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp (ranks.max'_mem hne)).2
  refine ⟨u, fun v => ?_⟩
  rw [hu]
  exact Finset.le_max' ranks _ (hm v)

private def vectorSpaceBasis (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    Module.Basis (Fin (finrank K V)) K V :=
  Module.finBasis K V

private theorem finite_pencil_rank_drop
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (p : Submodule k V) (q : k → Submodule k V)
    (h : ∀ v ∈ p, ∃ w : V, ∀ t : k, v + t • w ∈ q t) :
    {t : k | finrank k (q t) < finrank k p}.Finite := by
  classical
  let b := vectorSpaceBasis k p
  let v : Fin (finrank k p) → V := fun i => (b i : V)
  have hv : LinearIndependent k v := by
    exact b.linearIndependent.map' p.subtype
      (LinearMap.ker_eq_bot.mpr (fun _ _ he => Subtype.ext he))
  have hex : ∀ i, ∃ w : V, ∀ t : k, v i + t • w ∈ q t := by
    intro i
    exact h (v i) (b i).property
  choose w hw using hex
  refine (MaxRank.finite_dependent_pencil (K := k) v w hv).subset ?_
  intro t ht hlin
  change finrank k (q t) < finrank k p at ht
  change LinearIndependent k (fun i => v i + t • w i) at hlin
  let f : Fin (finrank k p) → q t :=
    fun i => ⟨v i + t • w i, hw i t⟩
  have hf : LinearIndependent k f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha' := congrArg (q t).subtype ha
    simp only [map_sum, map_smul, map_zero] at ha'
    exact Fintype.linearIndependent_iff.mp hlin a ha'
  have hcard := hf.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact (not_lt_of_ge hcard) ht

private theorem finite_rank_drop (S : Submodule k (D →ₗ[k] Dual k D))
    (x y : D) :
    {t : k | finrank k (values S (x + t • y)) < finrank k (values S x)}.Finite := by
  refine finite_pencil_rank_drop (values S x)
    (fun t : k => values S (x + t • y)) ?_
  intro v hv
  change ∃ B ∈ S, B x = v at hv
  obtain ⟨B, hB, rfl⟩ := hv
  refine ⟨B y, fun t => ?_⟩
  change ∃ C ∈ S, C (x + t • y) = B x + t • B y
  exact ⟨B, hB, by rw [map_add, map_smul]⟩

private theorem perturb_max_rank [Infinite k]
    (S : Submodule k (D →ₗ[k] Dual k D)) (u w : D)
    (hu : ∀ v, finrank k (values S v) ≤ finrank k (values S u))
    {bad : Set k} (hbad : bad.Finite) :
    ∃ t : k, t ∉ bad ∧
      ∀ v, finrank k (values S v) ≤ finrank k (values S (u + t • w)) := by
  classical
  have avoid : ∀ s : Set k, s.Finite → ∃ t : k, t ∉ s := by
    intro s hs
    by_contra! h
    exact (Set.infinite_univ : (Set.univ : Set k).Infinite)
      (hs.subset (fun t _ => h t))
  obtain ⟨t, ht⟩ := avoid _ (hbad.union (finite_rank_drop S u w))
  refine ⟨t, fun h => ht (Or.inl h), fun v => (hu v).trans ?_⟩
  exact le_of_not_gt (fun h => ht (Or.inr h))

private theorem finite_affine_zeros (a b : k) (h : a ≠ 0 ∨ b ≠ 0) :
    {t : k | a + t * b = 0}.Finite := by
  refine (Set.finite_singleton (-a / b)).subset ?_
  intro t ht
  change a + t * b = 0 at ht
  change t = -a / b
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, mul_zero, add_zero] at ht
    exact h.elim (fun ha => ha ht) (fun h' => h' hb)
  apply (eq_div_iff hb).mpr
  calc
    t * b = -a + (a + t * b) := by ring
    _ = -a := by rw [ht, add_zero]

private theorem finite_entry_zeros (B : D →ₗ[k] Dual k D) (u w y : D)
    (h : B u y ≠ 0 ∨ B w y ≠ 0) :
    {t : k | B (u + t • w) y = 0}.Finite := by
  refine (finite_affine_zeros (B u y) (B w y) h).subset ?_
  intro t ht
  change B (u + t • w) y = 0 at ht
  change B u y + t * B w y = 0
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] using ht

private theorem finite_diagonal_zeros (Q : D →ₗ[k] Dual k D) (u w : D)
    (hu : Q u u = 0) (hw : Q w w ≠ 0) :
    {t : k | Q (u + t • w) (u + t • w) = 0}.Finite := by
  refine ((finite_affine_zeros (Q u w + Q w u) (Q w w)
    (Or.inr hw)).insert 0).subset ?_
  intro t ht
  change Q (u + t • w) (u + t • w) = 0 at ht
  have he : t * (Q u w + Q w u + t * Q w w) = 0 := by
    calc
      _ = Q (u + t • w) (u + t • w) := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hu]
        ring
      _ = 0 := ht
  exact mul_eq_zero.mp he

private theorem exists_nonzero_entry (A : Submodule k (D →ₗ[k] Dual k D))
    (hne : A ≠ ⊥) :
    ∃ B ∈ A, ∃ x y : D, B x y ≠ 0 := by
  by_contra! h
  apply hne
  refine le_antisymm ?_ bot_le
  intro B hB
  have hzero : B = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact h B hB x y
  subst B
  exact Submodule.zero_mem _

private theorem exists_nonzero_diagonal (h2 : (2 : k) ≠ 0)
    (Q : D →ₗ[k] Dual k D) (hs : ∀ x y, Q x y = Q y x)
    {x y : D} (hxy : Q x y ≠ 0) :
    ∃ w : D, Q w w ≠ 0 := by
  by_contra! h
  have he := h (x + y)
  simp only [map_add, LinearMap.add_apply] at he
  rw [h x, h y, hs y x, zero_add, add_zero] at he
  apply mul_ne_zero h2 hxy
  rw [two_mul]
  exact he

theorem choose [Infinite k] (h2 : (2 : k) ≠ 0) (S A : Submodule k (D →ₗ[k] Dual k D))
    (hs : ∀ B ∈ S, ∀ x y, B x y = B y x)
    (ha : ∀ B ∈ A, ∀ x, B x x = 0)
    (hne : A ≠ ⊥) (hp : pairs S A) :
    ∃ u : D, (∀ v, finrank k (values S v) ≤ finrank k (values S u)) ∧
      (∃ B ∈ A, B u ≠ 0) ∧ (∃ Q ∈ S, Q u u ≠ 0) := by
  classical
  obtain ⟨B, hB, x, y, hxy⟩ := exists_nonzero_entry A hne
  have hex : ∃ Q ∈ S, Q x y ≠ 0 := by
    by_contra! h
    exact hxy (hp x y h B hB)
  obtain ⟨Q, hQ, hQxy⟩ := hex
  obtain ⟨w, hw⟩ := exists_nonzero_diagonal h2 Q (hs Q hQ) hQxy
  obtain ⟨z, hz⟩ := exists_max_rank S
  obtain ⟨s, huB, humax⟩ := perturb_max_rank S z x hz
    (finite_entry_zeros B z x y (Or.inr hxy))
  let u := z + s • x
  change B u y ≠ 0 at huB
  have hgood : ∃ p : D,
      (∀ v, finrank k (values S v) ≤ finrank k (values S p)) ∧
      B p y ≠ 0 ∧ Q p p ≠ 0 := by
    by_cases hdiag : Q u u = 0
    · obtain ⟨t, ht, htmax⟩ := perturb_max_rank S u w humax
        ((finite_entry_zeros B u w y (Or.inl huB)).union
          (finite_diagonal_zeros Q u w hdiag hw))
      exact ⟨u + t • w, htmax, fun he => ht (Or.inl he),
        fun he => ht (Or.inr he)⟩
    · exact ⟨u, humax, huB, hdiag⟩
  obtain ⟨p, hpmax, hpB, hpQ⟩ := hgood
  refine ⟨p, hpmax, ⟨B, hB, ?_⟩, ⟨Q, hQ, hpQ⟩⟩
  intro he
  exact hpB (congrArg (fun f : Dual k D => f y) he)

end RankCriteria.SharpSelection

end
