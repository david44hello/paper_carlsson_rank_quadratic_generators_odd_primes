-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.ZeroProducts
public import RankCriteria.Words

@[expose] public section
noncomputable section

namespace RankCriteria.Vanishing

open Module

variable {k T D : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Theorem 18.6. The common product annihilator is tested on the
generators. The conclusion concerns the entire algebra of nonempty words. -/
theorem products (X : D →ₗ[k] End k T)
    (hc : ∀ a b, Commute (X a) (X b)) (hn : ∀ a, IsNilpotent (X a))
    (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (hm : ∀ η ∈ A, ∃ Y : D → End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T)) :
    let q := finrank k T / p
    (∀ η ∈ A, ∀ v : Radical.annihilator X, η.flip v ≠ 0 →
      ∀ l : List {a : D // η a v = 0}, q ≤ l.length →
        ∀ B ∈ Words.generated X, (l.map fun a => X a.val).prod * B = 0) ∧
    (2 ≤ finrank k (ZeroProducts.support X A) → q < p →
      Words.generated X ^ (q+1) = ⊥) := by
  constructor
  · intro η hη v hv l hl
    obtain ⟨Y,hY⟩ := hm η hη
    exact Words.annihilates X _ (ZeroProducts.at_direction p X hc hn η Y hY v hv l hl)
  · intro ha hq
    exact Words.power X _ (ZeroProducts.all_words p X hc hn A hm ha hq)

end RankCriteria.Vanishing

end
