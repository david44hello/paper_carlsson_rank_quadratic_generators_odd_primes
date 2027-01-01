-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.FreeRows
public import RankCriteria.ContractRows
public import RankCriteria.DiagonalCycle
public import RankCriteria.TensorEvaluation
public import RankCriteria.CoefficientWeight

@[expose] public section
noncomputable section

namespace RankCriteria.PowerCochain

open Module

open MultiBox OrbitOperators SlotMaps DiagonalChange
variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {R C D : Type*} [AddCommGroup D] [Module (ZMod p) D] [CommRing R] [Algebra (ZMod p) R] [CharP R p]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]

set_option maxHeartbeats 1600000 in
/-- On free chains equipped with a cyclic diagonal, every even
component evaluated on a tensor of a homogeneous filtered cocycle
is cohomologous to a cocycle of the original filtration. -/
theorem project (hp : Odd p) (n s : ℕ) (hs : s ≤ p-1)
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
    (hb : ∀ j, p*n < j → ∀ c, Δ j c ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → ((ι → ZMod p) × Ω), p*n < ∑ l, deg (b l) ∧ tensor (e ∘ b) = v})
    (hΔ : ∀ j i c, Δ j (back (p := p) C J y i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p σ j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (u : C →ₗ[ZMod p] ZMod p) (hu : ∀ c, u (bd c) = 0)
    (hdeg : ∀ x, deg x ≠ n → ∀ r : R, u (r • e x) = 0)
    (hwt : ∀ r ∈ J^(s+1), ∀ c, u (r • c) = 0)
    (m : ℕ) (hm : Even m) :
    ∃ v B : C →ₗ[ZMod p] ZMod p, (∀ c, v (bd c) = 0) ∧
      (∀ r ∈ J^(s+1), ∀ c, v (r • c) = 0) ∧
      ∀ c, read (fun _ => u) (Δ m c) = v c + B (bd c) := by
  classical
  let A := Box p s ι
  let o := MultiBox.zero p s ι
  let t := fun i : ι => forward p s i
  let f := back (p := p) C J y
  let w : C →ₗ[ZMod p] (A → ZMod p) := OrbitCoefficients.lift J y u
  have hw (c) : w (bd c) = 0 := by
    funext b
    change OrbitCoefficients.multiplier b * u (OrbitCoefficients.word J y b • bd c) = 0
    rw [← map_smul,hu,mul_zero]
  have hwdeg (x) (h : deg x ≠ n) : w (e x) = 0 := by
    funext b
    change OrbitCoefficients.multiplier b * u (OrbitCoefficients.word J y b • e x) = 0
    rw [hdeg x h,mul_zero]
  have ho (c) : w c o = u c := by
    simp [w,o,OrbitCoefficients.lift,OrbitCoefficients.multiplier,
      OrbitCoefficients.word,weight,MultiBox.zero]
  have hwf : ∀ i c, w (f i c) = (t i ^ (p-1)).mulVec (w c) :=
    (operators J y hn w).1 (OrbitStep.equation J y hn u hwt)
  obtain ⟨W,hW,hσ,hreadW,hbig,hwg⟩ :=
    TensorEvaluation.evaluate hp n e deg tensor span read hread (bd.restrictScalars (ZMod p))
      d σ hd hr w hw hwdeg o u ho
  obtain ⟨_,_,_,a,_,F,hF0,hFdeg,_,hF⟩ := PowerProjection.projection p s hs ι
  obtain ⟨Z,hZE,hZb,hZf,hZ0,hZ⟩ :=
    DiagonalCycle.cycle (bd.restrictScalars (ZMod p)) d σ f g (fun i => t i ^ (p-1))
      W hW hσ (fun i => hwg _ _ _ (hg i) (hwf i)) Δ (p*n)
      (fun j hj c => hbig _ (hb j hj c)) hΔ hc hz a
  have hf (i c) : f i (bd c) = bd (f i c) :=
    (map_smul bd ((1+(y i).val)^(p-1)) c).symm
  obtain ⟨v,B,hv,hfv,hrep⟩ := ContractRows.extract t f (FreeRows.acyclic s J y hn e hfree)
    (bd.restrictScalars (ZMod p)) hbd hf a.val.val F hF0
    (fun j α b x h => ((hFdeg j).1 α b x h).1) hF Z (p*n) hZb hZf hZ0 hZ m hm
  let z : C →ₗ[ZMod p] ZMod p := (LinearMap.proj o).comp v
  have hz' (c) : z (bd c) = 0 := congrFun (hv c) o
  refine ⟨z,(LinearMap.proj o).comp B,hz',?_,?_⟩
  · apply (CoefficientWeight.criterion J y hy hn z s bd hz').mpr
    refine ⟨v,hv,(operators J y hn v).2 hfv,?_⟩
    intro c
    rw [Finset.sum_eq_single o]
    · simp [z,o,basisFun,weight,digit,MultiBox.zero]
    · intro b _ hne
      have h : ∃ i, weight b i ≠ 0 := by
        by_contra! hall
        exact hne (Subtype.ext (funext fun i => Fin.ext (hall i)))
      obtain ⟨i,hi⟩ := h
      have hb0 : basisFun b 0 = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [digit,hi,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
      rw [hb0,mul_zero]
    · simp
  · intro c
    rw [← hreadW,← hZE m hm,hrep]
    rfl

end RankCriteria.PowerCochain

end
