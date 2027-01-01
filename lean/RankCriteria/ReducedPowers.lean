-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CochainClass
public import RankCriteria.PowerCochain
public import RankCriteria.DegreeSplit
public import RankCriteria.DegreeDiagonal

@[expose] public section
noncomputable section

namespace RankCriteria.ReducedPowers

open Module

open MultiBox OrbitOperators SlotMaps DiagonalChange
variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {R C D : Type*} [AddCommGroup D] [Module (ZMod p) D] [CommRing R] [Algebra (ZMod p) R] [CharP R p]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open CochainClass
variable {I : Type*} [Fintype I] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

set_option maxHeartbeats 1000000 in
/-- The reduced-power deduction with the classical diagonal,
instability and the operation formula supplied on cohomology. -/
theorem preserve (hp : Odd p) (s : ℕ) (hs : s ≤ p-1)
    (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (e : Basis ((ι → ZMod p) × Ω) (ZMod p) C)
    (hfree : ∀ i x, back (p := p) C J y i (e x) = e (x.1 - Pi.single i 1, x.2))
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (deg : ((ι → ZMod p) × Ω) → ℕ)
    (tensor : (ZMod p → C) → D)
    (span : Submodule.span (ZMod p) (Set.range fun b : ZMod p → ((ι → ZMod p) × Ω) => tensor (e ∘ b)) = ⊤)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (bd : End R C) (hbd : ∀ c, bd (bd c) = 0) (d σ : End (ZMod p) D)
    (hd : ∀ b : ZMod p → ((ι → ZMod p) × Ω), ∃ ε : ZMod p → ZMod p, d (tensor (e ∘ b)) =
      ∑ j, ε j • tensor (Function.update (e ∘ b) j (bd (e (b j)))))
    (hr : ∀ b : ZMod p → ((ι → ZMod p) × Ω), σ (tensor (e ∘ b)) =
      (-1 : ZMod p)^(deg (b (-1)) * ∑ j ∈ Finset.univ.erase (-1), deg (b j)) •
        tensor (e ∘ (rotation p ((ι → ZMod p) × Ω) b)))
    (g : ι → End (ZMod p) D)
    (hg : ∀ i c, g i (tensor c) = tensor (back (p := p) C J y i ∘ c))
    (Δ : ℕ → C →ₗ[ZMod p] D)
    (hgrade : ∀ j x, Δ j (e x) ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → ((ι → ZMod p) × Ω), (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v})
    (hΔ : ∀ j i c, Δ j (back (p := p) C J y i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p σ j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (z : I → C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] V)
    (hq : ∀ B : C →ₗ[ZMod p] ZMod p, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (π : ℕ → End R C) (he : ∀ n x, π n (e x) = if deg x = n then e x else 0)
    (hπ : ∀ n c, π n (bd c) = bd (π (n+1) c))
    (P : ℕ → End (ZMod p) V)
    (hunstable : ∀ i n, n < 2*i → ∀ u : C →ₗ[ZMod p] ZMod p,
      (∀ c, u (bd c) = 0) → homogeneous e deg n u R → P i (q u) = 0)
    (hMay : ∀ i n, 2*i ≤ n → ∀ u : C →ₗ[ZMod p] ZMod p,
      (∀ c, u (bd c) = 0) → homogeneous e deg n u R →
      ∃ a : ZMod p, a ≠ 0 ∧ P i (q u) =
        a • q ((read (fun _ => u)).comp (Δ ((n-2*i)*(p-1))))) :
    ∀ i v, v ∈ filtered J bd q s → P i v ∈ filtered J bd q s := by
  intro i
  have hb := (DegreeDiagonal.degrees e deg tensor read hread Δ hgrade).1
  have hfin := DegreeSplit.split z e deg bd hh q hq π he hπ
  refine CochainClass.image e deg s J bd q π (fun n x hx => by simp [he,hx]) hπ hfin (P i) ?_
  intro n u hu hdeg hwt
  by_cases h : 2*i ≤ n
  · obtain ⟨a,_,hpow⟩ := hMay i n h u hu hdeg
    rw [hpow]
    apply Submodule.smul_mem
    have hm : Even ((n-2*i)*(p-1)) := by
      obtain ⟨m,heq⟩ := hp
      exact Even.mul_left (show Even (p-1) from ⟨m, by omega⟩) _
    obtain ⟨v,B,hv,hw,hrep⟩ := PowerCochain.project hp n s hs J y hn e hfree hy deg tensor span read hread bd hbd d σ hd hr g hg Δ
      (hb n) hΔ hc hz u hu hdeg hwt _ hm
    have hcomp : (read (fun _ => u)).comp (Δ ((n-2*i)*(p-1))) =
        v + B.comp (bd.restrictScalars (ZMod p)) := LinearMap.ext hrep
    rw [hcomp,map_add,hq,add_zero]
    exact ⟨v,hv,hw,rfl⟩
  · rw [hunstable i n (by omega) u hu hdeg]
    exact Submodule.zero_mem _

end RankCriteria.ReducedPowers

end
