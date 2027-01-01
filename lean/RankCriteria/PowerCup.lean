-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.PowerCochain
public import RankCriteria.DegreeDiagonal
public import RankCriteria.ScalarClasses
public import RankCriteria.FrobeniusSpan
public import RankCriteria.CochainClass

@[expose] public section
noncomputable section

namespace RankCriteria.PowerCup

open Module

open MultiBox OrbitOperators SlotMaps DiagonalChange
variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {R C D : Type*} [AddCommGroup D] [Module (ZMod p) D] [CommRing R] [Algebra (ZMod p) R] [CharP R p]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open ScalarClasses CochainClass FiniteTests
variable {k V : Type*} [Field k] [Algebra (ZMod p) k] [Ring V] [Algebra k V] [CharP V p]
    {I : Type*} [Fintype I]

set_option maxHeartbeats 1400000 in
/-- The cup-power deduction over any coefficient field extending
the prime field, with the diagonal and cup formula supplied. -/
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
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (hq : ∀ B : C →ₗ[ZMod p] k, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (hcup : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R →
      q (embed k u) ^ p = q (embed k ((read (fun _ => u)).comp (Δ 0))))
    (hcentral : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R → ∀ v : V, Commute (q (embed k u)) v) :
    ∀ n, Even n → ∀ v ∈ (fixed (p := p) k J bd s e deg n).map q,
      v ^ p ∈ (cycles (p := p) k J bd s).map q := by
  intro n he
  rw [ScalarClasses.extension J bd s e deg n z hh q hq]
  refine FrobeniusSpan.power _ _ ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    have hb := (DegreeDiagonal.degrees e deg tensor read hread Δ hgrade).1
    obtain ⟨v,B,hv,hw,hrep⟩ :=
      PowerCochain.project hp n s hs J y hn e hfree hy deg tensor span read hread bd hbd d σ hd hr g hg Δ
      (hb n) hΔ hc hz u hu.1.1 hu.2 hu.1.2 0 (by simp)
    have hcomp : embed k ((read (fun _ => u)).comp (Δ 0)) =
        embed k v + (embed k B).comp (bd.restrictScalars (ZMod p)) := by
      apply LinearMap.ext
      intro c
      simp [embed,hrep]
    rw [hcup n he u hu.1.1 hu.2,hcomp,map_add,hq,add_zero]
    refine ⟨embed k v,?_,rfl⟩
    exact ⟨fun c => by simp [embed,hv],fun r hr c => by simp [embed,hw r hr]⟩
  · rintro _ ⟨u,hu,rfl⟩ w _
    exact hcentral n he u hu.1.1 hu.2 w

end RankCriteria.PowerCup

end
