-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CycleTests

@[expose] public section
noncomputable section

namespace RankCriteria.DegreeSplit

open Module

variable {p : ℕ} [Fact p.Prime] {R C V : Type*}
    [CommRing R] [Algebra (ZMod p) R] [AddCommGroup C] [Module (ZMod p) C]
    [Module R C] [IsScalarTower (ZMod p) R C] [AddCommGroup V] [Module (ZMod p) V]

theorem split {I Γ : Type*} [Fintype I] (z : I → C)
    (e : Basis Γ (ZMod p) C) (deg : Γ → ℕ) (bd : End R C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] V)
    (hq : ∀ B : C →ₗ[ZMod p] ZMod p, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (π : ℕ → End R C) (he : ∀ n x, π n (e x) = if deg x = n then e x else 0)
    (hd : ∀ n c, π n (bd c) = bd (π (n+1) c))
    (u : C →ₗ[ZMod p] ZMod p) (hu : ∀ c, u (bd c) = 0) :
    ∃ S : Finset ℕ, q u = ∑ n ∈ S, q (u.comp ((π n).restrictScalars (ZMod p))) := by
  classical
  let S := Finset.univ.biUnion fun i => (e.repr (z i)).support.image deg
  have hsum (i) : (∑ n ∈ S, π n (z i)) = z i := by
    have hz := e.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hz
    let L := (e.repr (z i)).support
    have hm (x) (hx : x ∈ L) : deg x ∈ S :=
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem deg hx⟩
    let P : End (ZMod p) C := ∑ n ∈ S, (π n).restrictScalars (ZMod p)
    have hp (x) (hx : x ∈ L) : P (e x) = e x := by
      simp [P,LinearMap.sum_apply,he,hm x hx]
    have hP : P (z i) = z i := by
      rw [← hz,map_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [map_smul,hp x hx]
    simpa only [P,LinearMap.sum_apply,LinearMap.restrictScalars_apply] using hP
  refine ⟨S,?_⟩
  rw [← map_sum]
  refine CycleTests.detect z _ hh q hq _ _ hu ?_ ?_
  · intro c
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun n _ => ?_
    change u (π n (bd c)) = 0
    rw [hd,hu]
  · intro i
    rw [LinearMap.sum_apply]
    change u (z i) = ∑ n ∈ S, u (π n (z i))
    rw [← map_sum,hsum]

end RankCriteria.DegreeSplit

end
