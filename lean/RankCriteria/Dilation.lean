-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TripleBridge
public import RankCriteria.DualRange
public import RankCriteria.TripleConclusion

@[expose] public section
noncomputable section

namespace RankCriteria.Dilation

open Module

variable {k T D L : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup D] [Module k D]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The zero-product directions detected by the forms at u produce
all triple equations and hence the full divisibility conclusion
when one of the induced maps is invertible. -/
theorem exceptional (X : D →ₗ[k] End k T) (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (hc : ∀ a b, Commute (X a) (X b))
    (hm : ∀ η ∈ A, ∃ Y : D → End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (u : D) (hs : X u * X u ≠ 0) (ι : L →ₗ[k] D)
    (hd : ∀ v : L, v ≠ 0 → ∃ η ∈ A, η u (ι v) ≠ 0)
    (hl : ∀ v, X u * X (ι v) = 0) :
    let Z := TripleBridge.induced (X u) (X.comp ι) hl
      (fun v => (hc (ι v) u).eq.trans (hl v))
    (∀ f : Dual k L, ∃ P : LinearMap.ker (X u) →ₗ[k] T ⧸ LinearMap.range (X u), ∀ v w,
      (Z w).comp (P.comp (Z v)) - (Z v).comp (P.comp (Z w)) =
        f v • Z w - f w • Z v) ∧
    ((∃ v, Function.Bijective (Z v)) →
      p ^ (finrank k L - 1) ∣ finrank k (T ⧸ LinearMap.range (X u))) := by
  intro Z
  suffices htr : ∀ f : Dual k L, ∃ P : LinearMap.ker (X u) →ₗ[k] T ⧸ LinearMap.range (X u),
      ∀ v w, (Z w).comp (P.comp (Z v)) - (Z v).comp (P.comp (Z w)) =
        f v • Z w - f w • Z v from
    ⟨htr, TripleConclusion.divides p Z htr⟩
  intro f
  obtain ⟨η, hη, hf⟩ := DualRange.surjective A u ι hd f
  obtain ⟨Y, hY⟩ := hm η hη
  apply TripleBridge.bridge (X u) (X.comp ι) hl
    (fun v => (hc (ι v) u).eq.trans (hl v)) (fun v w => hc _ _) hs f (Y u) (fun v => Y (ι v))
  · intro v
    rw [← hf v]
    exact hY _ _
  · exact fun v w => ⟨η (ι v) (ι w), hY _ _⟩

end RankCriteria.Dilation

end
