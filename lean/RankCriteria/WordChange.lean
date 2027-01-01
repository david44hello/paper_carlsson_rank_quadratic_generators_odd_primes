-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.DivisionLaw

@[expose] public section
noncomputable section

namespace RankCriteria.WordChange

open Module

open Division
variable {R k V : Type*} [CommRing R] [Field k] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V] [FiniteDimensional k V]

theorem filtrations (J : Ideal R) (t q : ℕ) (x y : J)
    (hx : Generates J (layer J V t) x) (hy : Generates J (layer J V t) y)
    (hnx : IsNilpotent x.val) (hny : IsNilpotent y.val)
    (hq : finrank k (layer J V t ⧸ (J • (⊤ : Submodule R (layer J V t)))) + 1 ≤ q) :
    let W := layer J V t
    let Q := T J q W
    ∃ (B C : J →ₗ[R] End R Q) (u : (End R Q)ˣ),
      Divides J q W x B ∧ Divides J q W y C ∧ ↑u = B y ∧
      ∀ i : ℕ,
        words (fun s : J => (C s).restrictScalars k) ((input J q V t y).restrictScalars k) i =
          (words (fun s : J => (B s).restrictScalars k) ((input J q V t x).restrictScalars k) i).map
            ((↑(u ^ ((t : ℤ) - i)) : End R Q).restrictScalars k) ∧
        words (fun s : J => ((C s).restrictScalars k).dualMap)
            (LinearMap.range ((output J q W y).restrictScalars k).dualMap) i =
          (words (fun s : J => ((B s).restrictScalars k).dualMap)
            (LinearMap.range ((output J q W x).restrictScalars k).dualMap) i).map
              ((↑(u ^ ((q : ℤ) - i)) : End R Q).restrictScalars k).dualMap := by
  let W : Submodule R V := J ^ t • (⊤ : Submodule R V)
  haveI : FiniteDimensional k (layer J V t) :=
    Module.Finite.of_injective (W.subtype.restrictScalars k) W.subtype_injective
  obtain ⟨B,C,hB,hC,_,_,hc,u,hu,_⟩ :=
    DivisionLaw.division_law (W := layer J V t) (k := k) J q x y hx hy hnx hny hq
  exact ⟨B,C,u,hB,hC,hu,fun i => change_words (k := k) J q V t x y hx hy B C hB hC (hc y) u hu i⟩

end RankCriteria.WordChange

end
