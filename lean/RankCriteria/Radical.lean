-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Symplectic
public import RankCriteria.Iteration

@[expose] public section
noncomputable section

namespace RankCriteria.Radical

open Module

variable {k D T : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]

/-- A nonzero square and scalar mixed equations imply divisibility
controlled by the rank of the alternating form on the annihilator. -/
theorem radical_divisibility (X : D →ₗ[k] End k T) (Y : D → End k T)
    (η : D →ₗ[k] D →ₗ[k] k) (ha : ∀ a, η a a = 0)
    (hc : ∀ a b, Commute (X a) (X b))
    (hm : ∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (hsq : ∃ a, X a * X a ≠ 0) :
    let t := finrank k ((annihilator X).map η)
    p ^ t ∣ finrank k T ∧
      (2 * t < finrank k (LinearMap.range η) → p ^ (t + 1) ∣ finrank k T) := by
  obtain ⟨c, hsq⟩ := hsq
  have hiso : ∀ a ∈ annihilator X, ∀ b ∈ annihilator X, η a b = 0 := by
    intro a ha' b hb'
    exact Orthogonal.isotropic _ _ _ _ (X c) _ (hm a b) (ha' c)
      ((hc c a).eq.trans (ha' c)) (hb' c) ((hc c b).eq.trans (hb' c)) hsq
  obtain ⟨u, w, hu, pair, hw⟩ := Symplectic.choose_planes η ha (annihilator X) hiso
  have huu := fun i j => hiso (u i) (hu i) (u j) (hu j)
  have hp : Iteration.Planes (fun a b => η a b) u w := by
    refine ⟨fun i => by simp [pair], fun i j hij => ⟨huu _ _, ?_, ?_, hw _ _⟩⟩
    · simp [pair, hij]
    · have h := ha (w i + u j)
      simpa [map_add, ha, pair, Ne.symm hij] using h
  have hz : ∀ i, X (u i) * X (w i) = 0 := fun i => hu i (w i)
  obtain ⟨base, bonus⟩ := Iteration.pairs p X Y (fun a b => η a b) u w hc hm hp hz
  refine ⟨base, fun hr => bonus ?_⟩
  obtain ⟨a,b,hn,ho⟩ := Symplectic.extra_pair η ha u w huu hw pair hr
  exact ⟨a, b, Y a, Y b, η a b, hn, ho, hm a b⟩

end RankCriteria.Radical

end
