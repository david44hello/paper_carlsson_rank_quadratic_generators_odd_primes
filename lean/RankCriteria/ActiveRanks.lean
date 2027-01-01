-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ActiveRanks

open Module

open Finset
variable {k L ι : Type*} [Field k] [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [Fintype ι]

theorem covers (χ : ι → Dual k L) (s : Finset ι) (bin : ι → ℕ)
    (N : ℕ) (hbin : ∀ b, bin b < N) :
    finrank k (space χ s) ≤ ∑ j ∈ range N, finrank k (space χ (group s bin j)) := by
  classical
  let U : ℕ → Submodule k (Dual k L) := fun j => space χ (group s bin j)
  have hle : space χ s ≤ (range N).sup U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    have hu : space χ (group s bin (bin b)) ≤ (range N).sup U :=
      Finset.le_sup (f := U) (Finset.mem_range.mpr (hbin b))
    refine hu ?_
    apply Submodule.subset_span
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩, rfl⟩
  refine (Submodule.finrank_mono hle).trans ?_
  change finrank k ↥((range N).sup U) ≤ ∑ j ∈ range N, finrank k (U j)
  generalize range N = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U a) (t.sup U)
    omega

private theorem rank_le_of_generators (χ : ι → Dual k L) (s : Finset ι)
    {α : Type*} [Fintype α] (v : α → Dual k L)
    (h : ∀ b ∈ s, χ b ∈ Submodule.span k (Set.range v)) :
    finrank k (space χ s) ≤ Fintype.card α := by
  have hle : space χ s ≤ Submodule.span k (Set.range v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    exact h b hb
  refine (Submodule.finrank_mono hle).trans ?_
  apply finrank_range_le_card

theorem bound (χ : ι → Dual k L) (s : Finset ι) :
    finrank k (space χ s) ≤ s.card := by
  classical
  have h : finrank k (space χ s) ≤ Fintype.card ↥s := by
    apply rank_le_of_generators χ s (fun i : ↥s => χ i)
    intro b hb
    exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
  simpa using h

private theorem independent_step {n : ℕ} (v : Fin (n + 1) → Dual k L)
    (hv : LinearIndependent k (fun i : Fin n => v i.succ))
    (hx : v 0 ∉ Submodule.span k (Set.range (fun i : Fin n => v i.succ))) :
    LinearIndependent k v := by
  classical
  let W := Submodule.span k (Set.range (fun i : Fin n => v i.succ))
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  have hsum : (∑ i : Fin n, c i.succ • v i.succ) ∈ W := by
    refine Submodule.sum_mem W ?_
    intro i _
    exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hc0 : c 0 = 0 := by
    by_contra hne
    have hm : c 0 • v 0 ∈ W := by
      rw [eq_neg_of_add_eq_zero_left hc]
      exact W.neg_mem hsum
    apply hx
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
      W.smul_mem (c 0)⁻¹ hm
  rw [hc0, zero_smul, zero_add] at hc
  have htail : ∀ i : Fin n, c i.succ = 0 :=
    Fintype.linearIndependent_iff.mp hv (fun i => c i.succ) hc
  intro i
  cases i using Fin.cases with
  | zero => exact hc0
  | succ i => exact htail i

private theorem independent_generators (χ : ι → Dual k L) (s : Finset ι) :
    ∃ (n : ℕ) (l : Fin n → ι),
      (∀ i, l i ∈ s) ∧ LinearIndependent k (fun i => χ (l i)) ∧
      ∀ b ∈ s, χ b ∈ Submodule.span k (Set.range (fun i => χ (l i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · refine Fintype.linearIndependent_iff.mpr ?_
      intro c _ i
      exact Fin.elim0 i
    · simp
  | @insert a s ha ih =>
    obtain ⟨n, l, hl, hli, hgen⟩ := ih
    by_cases hx : χ a ∈ Submodule.span k (Set.range (fun i => χ (l i)))
    · refine ⟨n, l, ?_, hli, ?_⟩
      · intro i
        exact Finset.mem_insert.mpr (Or.inr (hl i))
      · intro b hb
        rcases Finset.mem_insert.mp hb with hba | hbs
        · subst b
          exact hx
        · exact hgen b hbs
    · let l' : Fin (n + 1) → ι := Fin.cons a l
      have hz : l' 0 = a := by simp [l']
      have hs (i : Fin n) : l' i.succ = l i := by simp [l']
      refine ⟨n + 1, l', ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          rw [hz]
          exact Finset.mem_insert_self _ _
        | succ i =>
          rw [hs]
          exact Finset.mem_insert.mpr (Or.inr (hl i))
      · apply independent_step
        · simpa only [hs] using hli
        · simpa only [hz, hs] using hx
      · intro b hb
        rcases Finset.mem_insert.mp hb with hba | hbs
        · subst b
          exact Submodule.subset_span ⟨0, congrArg χ hz⟩
        · have hr : Set.range (fun i => χ (l i)) ⊆
              Set.range (fun i => χ (l' i)) := by
            rintro _ ⟨i, rfl⟩
            exact ⟨i.succ, congrArg χ (hs i)⟩
          exact (Submodule.span_mono hr) (hgen b hbs)

theorem select (χ : ι → Dual k L) (s : Finset ι) :
    ∃ l : Fin (finrank k (space χ s)) → ι,
      (∀ i, l i ∈ s) ∧ LinearIndependent k (fun i => χ (l i)) := by
  classical
  obtain ⟨n, l, hl, hli, hgen⟩ := independent_generators χ s
  have hn : finrank k (space χ s) ≤ n := by
    simpa only [Fintype.card_fin] using
      rank_le_of_generators χ s (fun i => χ (l i)) hgen
  let e : Fin (finrank k (space χ s)) → Fin n := Fin.castLE hn
  have he : Function.Injective e := by
    intro i j hij
    have hval := congrArg (fun x : Fin n => x.val) hij
    exact Fin.ext hval
  exact ⟨fun i => l (e i), fun i => hl (e i), hli.comp e he⟩

end RankCriteria.ActiveRanks

end
