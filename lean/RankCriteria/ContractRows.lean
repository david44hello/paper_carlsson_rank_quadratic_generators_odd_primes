-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.ShiftRows

@[expose] public section
noncomputable section

namespace RankCriteria.ContractRows

open Module

open TensorEntry SlotMaps Rotation CyclicData CyclicStage KoszulRows KoszulSpike EndpointBasis
open PairAction GradedDescent DiagonalChange
variable {ι C A : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    [AddCommGroup C] [Module (ZMod p) C] [Fintype A] [DecidableEq A]

def coboundary (A : Type*) (bd : End (ZMod p) C) :
    End (ZMod p) (C →ₗ[ZMod p] (A → ZMod p)) where
  toFun v := v.comp bd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem horizontal (t u : ι → Matrix A A (ZMod p)) (f : ι → End (ZMod p) C)
    (Z : C →ₗ[ZMod p] ((ZMod p → A) → ZMod p))
    (h : ∀ i c, Z (f i c) = (TensorEntry.power (ZMod p) (u i)).mulVec (Z c))
    (F : Rows (ZMod p) ι A (ZMod p → A)) (α : ι → ℕ) :
    contract A Z (delta p (fun i => operate (ZMod p) (t i) (u i) - 1) F α) =
      delta p (fun i => twist (t i) (f i) - 1) (fun β => contract A Z (F β)) α := by
  let L := fun i => operate (ZMod p) (t i) (u i) - 1
  let M := fun i => twist (t i) (f i) - 1
  have hp (i : ι) (n : ℕ) (v : A → (ZMod p → A) → ZMod p) :
      contract A Z ((L i ^ n) v) = (M i ^ n) (contract A Z v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change contract A Z (L i ((L i ^ n) v)) = M i ((M i ^ n) (contract A Z v))
      rw [← ih]
      exact action _ _ _ _ (h i) _
  change contract A Z (∑ i, term p L i F α) = ∑ i, term p M i (fun β => contract A Z (F β)) α
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  split
  · rw [map_smul,hp]
  · exact map_zero _

/-- Contract the comparison rows with a total cocycle. The source
equivariance gives the conjugation action in every horizontal row. -/
theorem extract (t : ι → Matrix A A (ZMod p)) (f : ι → End (ZMod p) C)
    (hex : exactRows p (fun i => twist (t i) (f i) - 1))
    (bd : End (ZMod p) C) (hbd : ∀ c, bd (bd c) = 0)
    (hf : ∀ i c, f i (bd c) = bd (f i c))
    (a : ℕ) (F : ℕ → Rows (ZMod p) ι A (ZMod p → A))
    (h0 : F 0 = spike 0 (fun b => atom (ZMod p) (pureRow p b)))
    (hdeg : ∀ j α b x, F j α b x ≠ 0 → ∑ i, α i = j)
    (hF : ∀ j, act (differential (ZMod p) p a (rotation p A) j) (F (j+1)) =
      delta p (fun i => operate (ZMod p) (t i) (t i ^ (p-1)) - 1) (F j))
    (Z : ℕ → C →ₗ[ZMod p] ((ZMod p → A) → ZMod p))
    (N : ℕ) (hb : ∀ j, N < j → Z j = 0)
    (he : ∀ j i c, Z j (f i c) = (TensorEntry.power (ZMod p) (t i ^ (p-1))).mulVec (Z j c))
    (hc : ∀ c, Z 0 (bd c) = 0)
    (hz : ∀ j c, changed p a (pull (ZMod p) (rotation p A).symm) j (Z j c) =
      (-1:ZMod p)^j • Z (j+1) (bd c)) (m : ℕ) (hm : Even m) :
    ∃ v B : C →ₗ[ZMod p] (A → ZMod p), (∀ c, v (bd c) = 0) ∧
      (∀ i c, (t i).mulVec (v (f i c)) = v c) ∧
      ∀ c b, Z m c (pureRow p b) = v c b + B (bd c) b := by
  classical
  let M := fun i => twist (t i) (f i) - 1
  let Y := fun j α => contract A (Z (m+j)) (F j α)
  let D := coboundary A bd
  have hD (v) : D (D v) = 0 := by
    apply LinearMap.ext
    intro c
    change v (bd (bd c)) = 0
    rw [hbd,map_zero]
  have hcomm (i) : Commute (M i) D := by
    change M i * D = D * M i
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro c
    change (t i).mulVec (v (bd (f i c))) - v (bd c) =
      (t i).mulVec (v (f i (bd c))) - v (bd c)
    rw [hf]
  have bound (j) (h : N < j) : Y j = 0 := by
    funext α
    ext c b
    change contract A (Z (m+j)) (F j α) c b = 0
    simp [formula,hb _ (show N < m+j by omega)]
  have degree (j) : homogeneous j (Y j) := by
    intro α hn
    have h : F j α = 0 := by
      funext b x
      exact not_ne_iff.mp (fun h => hn (hdeg j α b x h))
    change contract A _ (F j α) = 0
    rw [h,map_zero]
  obtain ⟨hfirst,hs⟩ := ShiftRows.shift a bd Z hc hz m hm
  have first (c b) : Y 0 0 c b = Z m c (pureRow p b) := by
    simp [Y,formula,h0,spike,atom]
  have initial : D (Y 0 0) = 0 := by
    ext c b
    exact (first (bd c) b).trans (hfirst c b)
  have eqs (j α) : delta p M (Y j) α = (-1:ZMod p)^j • D (Y (j+1) α) := by
    rw [show delta p M (Y j) α = _ from
      (horizontal t (fun i => t i ^ (p-1)) f _ (he (m+j)) (F j) α).symm,← hF]
    ext c b
    change contract A _ _ c b =
      (-1:ZMod p)^j * contract A (Z (m+(j+1))) (F (j+1) α) (bd c) b
    rw [formula,formula]
    exact hs j c (F (j+1) α b)
  obtain ⟨v,B,hv,hi,hrep⟩ := descend p M hex D hD hcomm Y N bound degree initial eqs
  refine ⟨v,B,fun c => LinearMap.congr_fun hv c,?_,?_⟩
  · intro i c
    exact sub_eq_zero.mp (LinearMap.congr_fun (hi i) c)
  · intro c b
    rw [← first,hrep]
    rfl

end RankCriteria.ContractRows

end
