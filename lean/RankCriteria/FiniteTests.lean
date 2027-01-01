-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.FiniteTests

open Module

variable {p : ℕ} [Fact p.Prime] {k C V : Type*} [Field k] [Algebra (ZMod p) k]
    [AddCommGroup C] [Module (ZMod p) C] [AddCommGroup V] [Module k V]

/-- Only the finite set of detected values needs a common finite
coordinate expansion. There is no finiteness assumption on chains. -/
theorem descend {I : Type*} [Fintype I] (z : I → C) (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (U : Submodule k (C →ₗ[ZMod p] k)) (S : Set (C →ₗ[ZMod p] ZMod p))
    (htest : ∀ f ∈ U, ∀ g ∈ U, (∀ i, f (z i) = g (z i)) → q f = q g)
    (he : ∀ u ∈ S, embed k u ∈ U)
    (f : C →ₗ[ZMod p] k) (hf : f ∈ U)
    (hs : ∀ ℓ : k →ₗ[ZMod p] ZMod p, ℓ.comp f ∈ S) :
    q f ∈ Submodule.span k ((fun u => q (embed k u)) '' S) := by
  classical
  let b := Module.Free.chooseBasis (ZMod p) k
  let t := Finset.univ.biUnion fun i : I => (b.repr (f (z i))).support
  let u := fun j => (b.coord j).comp f
  have hu : ∀ j, u j ∈ S := fun j => hs (b.coord j)
  let g : C →ₗ[ZMod p] k := ∑ j ∈ t, b j • embed k (u j)
  have hg : g ∈ U := by
    unfold g
    exact U.sum_mem fun j _ => U.smul_mem (b j) (he (u j) (hu j))
  have hagree : ∀ i, f (z i) = g (z i) := by
    intro i
    have hsub : (b.repr (f (z i))).support ⊆ t := by
      intro j hj
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩
    calc
      f (z i) = ∑ j ∈ (b.repr (f (z i))).support,
          b.repr (f (z i)) j • b j := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.linearCombination_repr (f (z i))).symm
      _ = ∑ j ∈ t, b.repr (f (z i)) j • b j := by
        refine Finset.sum_subset hsub ?_
        intro j _ hj
        have hz : b.repr (f (z i)) j = 0 := by
          by_contra h
          exact hj (Finsupp.mem_support_iff.mpr h)
        rw [hz, zero_smul]
      _ = g (z i) := by
        unfold g
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl ?_
        intro j _
        change b.repr (f (z i)) j • b j =
          b j * algebraMap (ZMod p) k (b.repr (f (z i)) j)
        rw [Algebra.smul_def, mul_comm]
  rw [htest f hf g hg hagree]
  unfold g
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u j, hu j, rfl⟩)

end RankCriteria.FiniteTests

end
