-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.AdaptFlag

open Module

open Finset
variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] [FiniteDimensional k L]

open scoped Classical in
private lemma extendTo (U : Submodule k L) (s : Finset L) (n : ℕ)
    (hle : Submodule.span k (s : Set L) ≤ U)
    (hc : s.card = finrank k (Submodule.span k (s : Set L)))
    (hbound : finrank k U ≤ s.card + n) :
    ∃ t : Finset L, Submodule.span k (t : Set L) = U ∧
      t.card = finrank k U ∧
      ∀ W : Submodule k L, W ≤ Submodule.span k (s : Set L) →
        t.filter (fun x => x ∈ W) = s.filter (fun x => x ∈ W) := by
  induction n generalizing s with
  | zero =>
      have he : Submodule.span k (s : Set L) = U := by
        apply Submodule.eq_of_le_of_finrank_eq hle
        apply le_antisymm (Submodule.finrank_mono hle)
        simpa only [Nat.add_zero, hc] using hbound
      exact ⟨s, he, by rw [hc, he], fun _ _ => rfl⟩
  | succ n ih =>
      by_cases he : Submodule.span k (s : Set L) = U
      · exact ⟨s, he, by rw [hc, he], fun _ _ => rfl⟩
      obtain ⟨x, hx, hxn⟩ :
          ∃ x : L, x ∈ U ∧ x ∉ Submodule.span k (s : Set L) := by
        by_contra! h
        exact he (le_antisymm hle (fun y hy => h y hy))
      have hxs : x ∉ s := by
        intro h
        exact hxn (Submodule.subset_span (show x ∈ (s : Set L) from h))
      have hinc : Submodule.span k (s : Set L) ≤
          Submodule.span k (↑(insert x s) : Set L) := by
        apply Submodule.span_mono
        intro y hy
        exact Finset.mem_insert.mpr (Or.inr hy)
      have hle' : Submodule.span k (↑(insert x s) : Set L) ≤ U := by
        apply Submodule.span_le.mpr
        intro y hy
        rcases Finset.mem_insert.mp (show y ∈ insert x s from hy) with h | h
        · rw [h]
          exact hx
        · exact hle (Submodule.subset_span (show y ∈ (s : Set L) from h))
      have hlt : finrank k (Submodule.span k (s : Set L)) <
          finrank k (Submodule.span k (↑(insert x s) : Set L)) := by
        apply lt_of_le_of_ne (Submodule.finrank_mono hinc)
        intro h
        apply hxn
        rw [Submodule.eq_of_le_of_finrank_eq hinc h]
        apply Submodule.subset_span
        simp
      have hcard : (insert x s).card = s.card + 1 := by
        simp [hxs]
      have hc' : (insert x s).card =
          finrank k (Submodule.span k (↑(insert x s) : Set L)) := by
        apply le_antisymm
        · rw [hcard, hc]
          exact Nat.succ_le_of_lt hlt
        · exact finrank_span_finset_le_card (R := k) (insert x s)
      obtain ⟨t, ht, hct, hprev⟩ :=
        ih (insert x s) hle' hc' (by omega)
      refine ⟨t, ht, hct, ?_⟩
      intro W hW
      have hxW : x ∉ W := fun h => hxn (hW h)
      rw [hprev W (hW.trans hinc)]
      simp [Finset.filter_insert, hxW]

open scoped Classical in
private lemma filter_of_span_eq (s : Finset L) (U : Submodule k L)
    (hs : Submodule.span k (s : Set L) = U) :
    s.filter (fun x => x ∈ U) = s := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, ?_⟩
    rw [← hs]
    exact Submodule.subset_span (show x ∈ (s : Set L) from hx)

open scoped Classical in
private lemma buildFlag (H : ℕ → Submodule k L) (hm : Monotone H) (N : ℕ) :
    ∃ s : Finset L, Submodule.span k (s : Set L) = H N ∧
      s.card = finrank k (H N) ∧
      ∀ j ≤ N, (s.filter fun x => x ∈ H j).card = finrank k (H j) := by
  induction N with
  | zero =>
      have hc0 : (∅ : Finset L).card =
          finrank k (Submodule.span k (↑(∅ : Finset L) : Set L)) := by
        apply le_antisymm
        · rw [Finset.card_empty]
          exact Nat.zero_le _
        · exact finrank_span_finset_le_card (R := k) (∅ : Finset L)
      obtain ⟨s, hs, hc, _⟩ :=
        extendTo (H 0) ∅ (finrank k (H 0)) (by simp) hc0 (by simp)
      refine ⟨s, hs, hc, ?_⟩
      intro j hj
      have hj' : j = 0 := by omega
      subst j
      rw [filter_of_span_eq s (H 0) hs, hc]
  | succ n ih =>
      obtain ⟨s, hs, hc, hcount⟩ := ih
      have hle : Submodule.span k (s : Set L) ≤ H (n + 1) := by
        rw [hs]
        exact hm (Nat.le_succ n)
      obtain ⟨t, ht, hct, hprev⟩ :=
        extendTo (H (n + 1)) s (finrank k (H (n + 1))) hle
          (by rw [hs, hc]) (by omega)
      refine ⟨t, ht, hct, ?_⟩
      intro j hj
      by_cases he : j = n + 1
      · subst j
        rw [filter_of_span_eq t (H (n + 1)) ht, hct]
      · have hjn : j ≤ n := by omega
        have hsub : H j ≤ Submodule.span k (s : Set L) := by
          rw [hs]
          exact hm hjn
        rw [hprev (H j) hsub]
        exact hcount j hjn

open scoped Classical in
theorem adapted (H : ℕ → Submodule k L) (hm : Monotone H) (N : ℕ) :
    ∃ e : Basis (Fin (finrank k L)) k L, ∀ j ≤ N,
      (univ.filter fun i => e i ∉ H j).card = finrank k L - finrank k (H j) := by
  obtain ⟨s, hs, hc, hcount⟩ := buildFlag H hm N
  obtain ⟨t, ht, hct, hprev⟩ :=
    extendTo (⊤ : Submodule k L) s (finrank k (⊤ : Submodule k L))
      le_top (by rw [hs, hc]) (by omega)
  have hct' : Fintype.card ↥t = finrank k L := by
    simpa using hct
  let f : Fin (finrank k L) ≃ ↥t := (Fintype.equivFinOfCardEq hct').symm
  let v : Fin (finrank k L) → L := fun i => (f i : L)
  have hr : Set.range v = (t : Set L) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (f i).property
    · intro hx
      refine ⟨f.symm ⟨x, hx⟩, ?_⟩
      simp [v]
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
    simp [hr, ht]
  have hli : LinearIndependent k v := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank <;>
      (first | exact hsp | simp)
  refine ⟨Basis.mk hli hsp, ?_⟩
  intro j hj
  have hsub : H j ≤ Submodule.span k (s : Set L) := by
    rw [hs]
    exact hm hj
  have hp : (univ.filter fun i => v i ∈ H j).card = finrank k (H j) := by
    rw [← hcount j hj, ← hprev (H j) hsub]
    refine Finset.card_bij (fun i _ => v i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(f i).property, (Finset.mem_filter.mp hi).2⟩
    · intro i _ i' _ he
      exact f.injective (Subtype.ext he)
    · intro x hx
      have hxv : x ∈ Set.range v := by
        rw [hr]
        exact (Finset.mem_filter.mp hx).1
      obtain ⟨i, rfl⟩ := hxv
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  have hadd :
      (univ.filter fun i => v i ∈ H j).card +
        (univ.filter fun i => v i ∉ H j).card =
          (univ : Finset (Fin (finrank k L))).card := by
    apply Finset.card_filter_add_card_filter_not
  rw [Finset.card_univ, Fintype.card_fin] at hadd
  have hb : ∀ i, Basis.mk hli hsp i = v i := by
    intro i
    simp
  simp only [hb]
  omega

end RankCriteria.AdaptFlag

end
