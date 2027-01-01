-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.PolynomialProjection
public import RankCriteria.PolynomialSpace
public import RankCriteria.PureReading

@[expose] public section
noncomputable section

namespace RankCriteria.PowerProjection

open Module

open MultiBox TensorEntry SlotMaps Rotation CyclicData CyclicStage KoszulRows KoszulSpike EndpointBasis

/-- The coordinate cochain equations for the polynomial space.
The map on invariant tensors is multiplication of functions. -/
theorem projection (p s : ℕ) [Fact p.Prime] (hs : s ≤ p-1) (ι : Type*) [Fintype ι] [LinearOrder ι] :
    let A := Box p s ι
    let t := fun i : ι => forward p s i
    let L := fun i => operate (ZMod p) (t i) (t i ^ (p-1)) - 1
    Submodule.span (ZMod p) (Set.range fun b : A => basisFun b) =
      Submodule.span (ZMod p) (Set.range fun b : A => PolynomialSpace.ordinary b) ∧
    LinearIndependent (ZMod p) (fun b : A => basisFun b) ∧
    (∀ (i : ι) (b : A) (x : ι → ZMod p), basisFun b (x - Pi.single i 1) =
      ∑ c : A, t i c b * basisFun c x) ∧
    ∃ a : (ZMod p)ˣ, (∀ j : ℕ, 0 < j → j < p-1 → a.val^j ≠ 1) ∧
    ∃ F : ℕ → Rows (ZMod p) ι A (ZMod p → A),
      F 0 = spike 0 (fun b => atom (ZMod p) (pureRow p b)) ∧
      (∀ n, supported p weight (total weight) n (F n) ∧
        act (symmetry (ZMod p) a.val.val (scale A a) n) (F n) = F n) ∧
      (∀ (c : (ZMod p → A) → ZMod p), (∀ x, c (rotation p A x) = c x) →
        ∀ y : ι → ZMod p,
        (∑ b, (∑ x, F 0 0 b x * c x) * basisFun b y) =
          ∑ x, c x * ∏ j, basisFun (x j) y) ∧
      ∀ n, act (differential (ZMod p) p a.val.val (rotation p A) n) (F (n+1)) =
        fun α => ∑ i, term p L i (F n) α := by
  intro A t L
  classical
  obtain ⟨hi,htr,a,ha,F,hF,hdeg,hδ⟩ := PolynomialProjection.projection p s hs ι
  refine ⟨PolynomialSpace.span p s ι hi,hi,htr,a,ha,F,hF,hdeg,?_,hδ⟩
  intro c hc y
  rw [PureReading.multiplication c hc y]
  refine Finset.sum_congr rfl ?_
  intro b _
  have he : ∑ x, F 0 0 b x * c x = c (pureRow p b) := by
    rw [hF]
    simp [spike,atom]
  rw [he]

end RankCriteria.PowerProjection

end
