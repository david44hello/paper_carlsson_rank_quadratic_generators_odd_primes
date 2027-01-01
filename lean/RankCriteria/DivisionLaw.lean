-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Division

@[expose] public section
noncomputable section

namespace RankCriteria.DivisionLaw

open Module

open RankCriteria.Division
variable {R k W : Type*} [CommRing R] [Field k] [Algebra k R]
    [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W] [FiniteDimensional k W]

/-- Division on the intrinsic quotient and change of generator. -/
theorem division_law (J : Ideal R) (q : ℕ) (x y : J)
    (hx : Generates J W x) (hy : Generates J W y)
    (hnx : IsNilpotent x.val) (hny : IsNilpotent y.val)
    (hq : finrank k (W ⧸ (J • (⊤ : Submodule R W))) + 1 ≤ q) :
    ∃ B C : J →ₗ[R] End R (T J q W),
      Divides J q W x B ∧ Divides J q W y C ∧
      (∀ D : J →ₗ[R] End R (T J q W), Divides J q W x D → D = B) ∧
      B x = 1 ∧ (∀ s r : J, Commute (B s) (B r)) ∧
      ∃ u : (End R (T J q W))ˣ,
        ↑u = B y ∧ ↑(u⁻¹) = C x ∧
        (∀ s : J, C s = (↑(u⁻¹) : End R (T J q W)) * B s) ∧
        output J q W y = (output J q W x).comp (B y ^ q) ∧
        ∀ n : ℕ,
          LinearMap.ker (mulBy (T J q W) (y.val ^ n)) =
            LinearMap.ker (mulBy (T J q W) (x.val ^ n)) ∧
          LinearMap.range (mulBy (T J q W) (y.val ^ n)) =
            LinearMap.range (mulBy (T J q W) (x.val ^ n)) := by
  obtain ⟨hker,hstab⟩ := descent J q W k x hx hnx hq
  obtain ⟨B,hB,hunique,hone,hcomm⟩ := division J q W x hx hker hstab
  obtain ⟨hker',hstab'⟩ := descent J q W k y hy hny hq
  obtain ⟨C,hC,_⟩ := division J q W y hy hker' hstab'
  exact ⟨B, C, hB, hC, hunique, hone, hcomm, change J q W x y hx hy B C hB hC⟩

end RankCriteria.DivisionLaw

end
