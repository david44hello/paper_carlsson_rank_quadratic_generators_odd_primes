-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SourceReflection
public import RankCriteria.SinkReflection
public import RankCriteria.SquareReduction
public import RankCriteria.NoSplit

@[expose] public section
noncomputable section

namespace RankCriteria.Indecomposable

open Module

open RankCriteria.Quiver

universe u
variable {k : Type*} [Field k]

/-- An indecomposable pair of maps between spaces of unequal dimension
has no nonzero nilpotent endomorphism. -/
theorem rigid (n : ℕ) :
    ∀ (U V : Type u) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (X Y : U →ₗ[k] V), finrank k U + finrank k V ≤ n → finrank k U ≠ finrank k V →
        Quiver.Indecomposable X Y → Rigid X Y := by
  induction n with
  | zero =>
    intro U V _ _ _ _ _ _ X Y hs hne _
    omega
  | succ n ih =>
    intro U V _ _ _ _ _ _ X Y hs hne hi
    rcases lt_or_gt_of_ne hne with h | h
    · apply SinkReflection.reflect X Y hi h
      intro W _ _ _ x y hw hw'
      exact ih W U x y (by omega) hw.ne hw'
    · apply SourceReflection.reflect X Y hi h
      intro W _ _ _ x y hw hw'
      exact ih V W x y (by omega) hw.ne' hw'

/-- In odd dimension, two nilpotents commuting with an indecomposable
square-zero pair have zero product, provided the pair has zero product. -/
theorem square {T : Type u} [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (X Y : End k T) (hc : Commute X Y) (hxx : X * X = 0) (hxy : X * Y = 0) (hyy : Y * Y = 0)
    (hod : Odd (finrank k T))
    (hi : ∀ L M : Submodule k T, IsCompl L M →
      L ≤ L.comap X → L ≤ L.comap Y → M ≤ M.comap X → M ≤ M.comap Y → L = ⊥ ∨ M = ⊥)
    (A B : End k T) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (hax : Commute A X) (hay : Commute A Y) (hbx : Commute B X) (hby : Commute B Y) :
    A * B = 0 := by
  apply SquareReduction.reduce X Y hxx hxy (hc.symm.eq.trans hxy) hyy hod
    ((RankCriteria.NoSplit.iff X Y).mpr hi) _ A B hA hB hax hay hbx hby
  intro U V _ _ _ _ _ _ x y hne hind
  exact rigid (finrank k U + finrank k V) U V x y le_rfl hne hind

end RankCriteria.Indecomposable

end
