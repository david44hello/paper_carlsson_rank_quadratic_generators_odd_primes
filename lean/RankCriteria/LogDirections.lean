-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LogSection
public import RankCriteria.Complement
public import RankCriteria.Dilation

@[expose] public section
noncomputable section

namespace RankCriteria.LogDirections

open Module

open RankCriteria.LogAction RankCriteria.Evaluation
variable {k T ι : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype ι] [DecidableEq ι]

/-- The logarithmic-direction calculation for the invertible-member
criterion, starting at the mixed positions of the coboundary equation. -/
theorem divisibility (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
    (hn : ∀ i, ((g i).val - 1) ^ (p-1) = 0)
    (A : Submodule k ((ι → k) →ₗ[k] (ι → k) →ₗ[k] k))
    (hm : ∀ η ∈ A, ∃ H : ι → End k T, ∀ i j, diff (g i) (H j) - diff (g j) (H i) =
      η (Pi.single i 1) (Pi.single j 1) • (1 : End k T))
    (u : ι → k) (L : Submodule k (ι → k)) :
    let X := LogSection.sectionMap p g
    X u * X u ≠ 0 → Disjoint L (Complement.undetected A u) →
    L ⊔ (LinearMap.ker (productMap X u) ⊓ Complement.undetected A u) =
        LinearMap.ker (productMap X u) →
    ∀ Z : L →ₗ[k] (T ⧸ LinearMap.range (X u)) →ₗ[k] LinearMap.ker (X u),
      (∀ v : L, ∀ t : T, (Z v ((LinearMap.range (X u)).mkQ t)).val = X v t) →
      (∃ v, Function.Bijective (Z v)) →
      p ^ (finrank k ↥(componentsAt X u ⊔ A.map (evalForms u)) -
        finrank k (componentsAt X u) - 1) ∣ finrank k (T ⧸ LinearMap.range (X u)) := by
  intro X hs hdis hcover Z he hi
  obtain ⟨hd,hl,hr⟩ := Complement.support X A u L hdis hcover
  have hcomm : ∀ a b, Commute (X a) (X b) :=
    LogSum.commute p g (fun i j => LogIdentity.commute p _ _ (hc i j))
  have mixed : ∀ η ∈ A, ∃ Y : (ι → k) → End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T) := by
    intro η ha
    obtain ⟨H,hH⟩ := hm η ha
    obtain ⟨Y,hY⟩ := (LogSection.section_mixed p g hc hn η H hH).2
    exact ⟨Y,hY⟩
  rw [← hr]
  apply (Dilation.exceptional p X A hcomm mixed u hs L.subtype hd hl).2
  obtain ⟨v,hv⟩ := hi
  refine ⟨v, ?_⟩
  have eq : TripleBridge.induced (X u) (X.comp L.subtype) hl
      (fun w => (hcomm (L.subtype w) u).eq.trans (hl w)) v = Z v := by
    ext t
    exact (he v t).symm
  rw [eq]
  exact hv

end RankCriteria.LogDirections

end
