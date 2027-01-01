-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.BlockCount
public import RankCriteria.BlockSplit

@[expose] public section
noncomputable section

namespace RankCriteria.SingleBlock

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- For commuting operators with Y nilpotent, either the kernel of Y has
dimension at most twice the rank of X, or there is a single nonzero Jordan
block for Y split off by a common invariant complement and killed by X. -/
theorem dichotomy (X Y : End k T) (hc : Commute X Y) (hn : IsNilpotent Y) :
    finrank k (LinearMap.ker Y) ≤ 2 * finrank k (LinearMap.range X) ∨
    ∃ L M : Submodule k T, IsCompl L M ∧ BlockSplit.Single Y L ∧ L ≤ LinearMap.ker X ∧
      LinearMap.range X ≤ M ∧ L ≤ L.comap Y ∧ M ≤ M.comap Y := by
  rcases le_or_gt (finrank k (LinearMap.ker Y)) (2 * finrank k (LinearMap.range X)) with h | h
  · exact Or.inl h
  obtain ⟨i,v,hx,hy,hv⟩ := BlockCount.chain X Y hn h
  exact Or.inr (BlockSplit.split X Y hc i v hx hy hv)

end RankCriteria.SingleBlock

end
