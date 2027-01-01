-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.QuotientSpectrum
public import RankCriteria.Kernel

@[expose] public section
noncomputable section

namespace RankCriteria.JointBounds

open Module

variable {k T : Type*} [Field k] [IsAlgClosed k] [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The inside and quotient operators have combined multiplicity
at most the dimension divided by p. -/
theorem multiplicities (x z K Y : End k T)
    (hxz : x * z = 0) (hzx : z * x = 0)
    (hm : x * K - K * x - (z * Y - Y * z) = 1) (a : k) :
    (QuotientSpectrum.inside x K).charpoly.rootMultiplicity a +
    ((QuotientSpectrum.toQuotient x Y).comp
      (QuotientSpectrum.fromQuotient x z hxz hzx)).charpoly.rootMultiplicity a ≤
    finrank k T / p := by
  rw [← QuotientSpectrum.total x z K Y hxz hzx a, ← LinearMap.finrank_maxGenEigenspace_eq]
  exact (Kernel.dimension p x z K Y hxz hzx hm).2.2 a

end RankCriteria.JointBounds

end
