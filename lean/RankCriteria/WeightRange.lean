-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.WordRank
public import RankCriteria.WordClosed
public import RankCriteria.WordOrder
public import RankCriteria.PairCount

@[expose] public section
noncomputable section

namespace RankCriteria.WeightRange

open Module

open PairCount Greedy

variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype α] [DecidableEq α]

/-- Weighted exterior monomial bound from left multiplication by the
letters and projections to the bidegrees. -/
theorem bound (v : Finset α → V) (w : α → ℕ) (s L : ℕ)
    (μ : α → End k V) (hz : ∀ i A, i ∈ A → μ i (v A) = 0)
    (hs : ∀ i A, i ∉ A → ∃ r : k, r ≠ 0 ∧ μ i (v A) = r • v (insert i A))
    (π : ℕ × ℕ → End k V)
    (hfix : ∀ A, π (A.card, weight w A) (v A) = v A)
    (hzero : ∀ b A, b ≠ (A.card, weight w A) → π b (v A) = 0)
    (hdim : finrank k V < 4 * 2 ^ s)
    (hsmall : ∃ b ∈ occupied v w s, b ≤ L)
    (hgap : Gaps (occupied v w s) (L+1)) :
    ∀ b ∈ occupied v w s, b ≤ 21*L+10 := by
  classical
  obtain ⟨c,hc,hins⟩ := WordOrder.order α
  let F := Finset.univ.filter (retained k v c)
  have mem (A : Finset α) : A ∈ F ↔ retained k v c A := by simp [F]
  have hdown : ∀ A ∈ F, ∀ B : Finset α, B ⊆ A → B ∈ F := by
    intro A hA B hAB
    exact (mem B).mpr (WordClosed.closed v c hins μ hz hs A B hAB ((mem A).mp hA))
  have hsize := WordRank.bound (k := k) v c hc F (fun A hA => (mem A).mp hA)
  have he : occupied v w s = (layer F s).image (weight w) := by
    ext b
    simp only [occupied, layer, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, ⟨hAs, hn⟩, rfl⟩
      obtain ⟨B,hB,hret⟩ := WordRank.representative v c
        (fun S => (S.card, weight w S)) π hfix hzero A hn
      exact ⟨B, ⟨(mem B).mpr hret, (congrArg Prod.fst hB).trans hAs⟩, congrArg Prod.snd hB⟩
    · rintro ⟨A, ⟨hA,hAs⟩, rfl⟩
      refine ⟨A, ⟨hAs, ?_⟩, rfl⟩
      intro hn
      apply (mem A).mp hA
      rw [hn]
      exact Submodule.zero_mem _
  rw [he] at hsmall hgap ⊢
  exact range_count F w s L hdown (hsize.trans_lt hdim) hsmall hgap

end RankCriteria.WeightRange

end
