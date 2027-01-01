-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.LayerWords

open Module

variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]
variable [FiniteDimensional k T]

theorem full (B : L →ₗ[k] T) (e : T)
    (hgen : Submodule.span k (Set.range fun l : List L => (l.map B).prod) = ⊤)
    (s : ℕ) (hs : 0 < s)
    (hd : finrank k (LinearMap.range (Algebra.lmul k T e)) ≤ s) :
    LinearMap.range (Algebra.lmul k T e) ≤
      Submodule.span k {v | ∃ l : List L, l.length < s ∧ v = e * (l.map B).prod} := by
  let U : ℕ → Submodule k T := fun n =>
    Submodule.span k {v | ∃ l : List L, l.length < n ∧ v = e * (l.map B).prod}
  let I : Submodule k T := LinearMap.range (Algebra.lmul k T e)
  change I ≤ U s
  have hmono : Monotone U := by
    intro m n hmn
    apply Submodule.span_mono
    rintro v ⟨l, hl, rfl⟩
    exact ⟨l, lt_of_lt_of_le hl hmn, rfl⟩
  have hUI (n : ℕ) : U n ≤ I := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨l, _, rfl⟩
    exact ⟨(l.map B).prod, rfl⟩
  by_cases h : ∃ n : ℕ, n < s ∧ U n = U (n + 1)
  · obtain ⟨n, hn, heq⟩ := h
    have hmul (a : L) : U n ≤ (U n).comap (Algebra.lmul k T (B a)) := by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨l, hl, rfl⟩
      change B a * (e * (l.map B).prod) ∈ U n
      rw [heq]
      apply Submodule.subset_span
      refine ⟨a :: l, ?_, ?_⟩
      · exact Nat.succ_lt_succ hl
      · simp only [List.map_cons, List.prod_cons]
        exact mul_left_comm _ _ _
    have hword (l : List L) : e * (l.map B).prod ∈ U n := by
      induction l with
      | nil =>
        rw [heq]
        apply Submodule.subset_span
        exact ⟨[], Nat.zero_lt_succ n, rfl⟩
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [mul_left_comm e (B a)]
        exact hmul a ih
    have htop : (⊤ : Submodule k T) ≤ (U n).comap (Algebra.lmul k T e) := by
      rw [← hgen]
      refine Submodule.span_le.mpr ?_
      rintro v ⟨l, rfl⟩
      exact hword l
    refine le_trans ?_ (hmono hn.le)
    rintro v ⟨x, rfl⟩
    exact htop (show x ∈ (⊤ : Submodule k T) by simp)
  · have hdim : ∀ n : ℕ, n ≤ s → n ≤ finrank k (U n) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hlt : U n < U (n + 1) :=
          lt_of_le_of_ne (hmono (Nat.le_succ n)) (fun heq => h ⟨n, hn, heq⟩)
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt (ih (Nat.le_of_lt hn))
            (Submodule.finrank_lt_finrank_of_lt hlt))
    exact (Submodule.eq_of_le_of_finrank_le (hUI s)
      (hd.trans (hdim s le_rfl))).ge

end RankCriteria.LayerWords

end
