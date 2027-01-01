-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.BoxShift
public import RankCriteria.BoxTriangle
public import RankCriteria.BoxEdge
public import RankCriteria.BoxFree
public import RankCriteria.BoxFunction
public import RankCriteria.TensorProjection

@[expose] public section
noncomputable section

namespace RankCriteria.PolynomialProjection

open Module

open MultiBox TensorEntry SlotMaps Rotation CyclicData CyclicStage KoszulRows KoszulSpike EndpointBasis
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private theorem primitive (p : ℕ) [Fact p.Prime] :
    ∃ a : (ZMod p)ˣ, ∀ j : ℕ, 0 < j → j < p-1 → a.val^j ≠ 1 := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have horder : orderOf a = p-1 := by
    rw [ha,Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  refine ⟨a,fun j hj hlt h => ?_⟩
  have he : a^j = 1 := Units.ext (by simpa using h)
  exact (not_le.mpr hlt) (horder ▸ Nat.le_of_dvd hj (orderOf_dvd_of_pow_eq_one he))

private theorem atom_single {p : ℕ} [Fact p.Prime] {A : Type*} [DecidableEq A] (a : A) :
    atom (ZMod p) a = Pi.single a 1 := by
  classical
  funext b
  by_cases h : b = a <;> simp [atom,h,Pi.single_apply]

theorem projection (p s : ℕ) [Fact p.Prime] (hs : s ≤ p-1) (ι : Type*) [Fintype ι] [LinearOrder ι] :
    let A := Box p s ι
    let t := fun i : ι => forward p s i
    let L := fun i => operate (ZMod p) (t i) (t i ^ (p-1)) - 1
    LinearIndependent (ZMod p) (fun b : A => basisFun b) ∧
    (∀ (i : ι) (b : A) (x : ι → ZMod p), basisFun b (x - Pi.single i 1) =
      ∑ c : A, t i c b * basisFun c x) ∧
    ∃ a : (ZMod p)ˣ, (∀ j : ℕ, 0 < j → j < p-1 → a.val^j ≠ 1) ∧
    ∃ F : ℕ → Rows (ZMod p) ι A (ZMod p → A),
      F 0 = spike 0 (fun b => atom (ZMod p) (pureRow p b)) ∧
      (∀ n, supported p weight (total weight) n (F n) ∧
        act (symmetry (ZMod p) a.val.val (scale A a) n) (F n) = F n) ∧
      ∀ n, act (differential (ZMod p) p a.val.val (rotation p A) n) (F (n+1)) =
        fun α => ∑ i, term p L i (F n) α := by
  intro A t L
  classical
  letI : Nonempty (Box p s ι) := ⟨MultiBox.zero p s ι⟩
  have hpow (i : ι) : t i ^ p = 1 := by
    unfold t forward
    rw [add_pow_char_of_commute p (Commute.one_left _),BoxShift.power,add_zero,one_pow]
  have hcomm (i j : ι) : Commute (t i) (t j) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right (BoxShift.commute p s i j))
  have hbound (b : A) : (∑ i, weight b i) ≤ p-1 := b.property.trans hs
  have eqs (b : A) (hb : (∑ i, weight b i) = p-1) : s = p-1 :=
    le_antisymm hs (hb ▸ (show (∑ i, weight b i) ≤ s from b.property))
  obtain ⟨a,ha⟩ := primitive p
  refine ⟨BoxFree.independent p s ι,fun i b x => BoxFunction.translate i b x,a,ha,?_⟩
  refine TensorProjection.projection p a ha weight hbound (MultiBox.zero p s ι) ?_
    (MultiBox.ceiling p s) ?_ t (fun i => t i ^ (p-1)) ?_ hcomm
    (fun i j => ((hcomm i j).pow_left _).pow_right _) hpow ?_ ?_
    (fun i => BoxTriangle.triangular_pow p s i _) ?_ ?_
  · intro b hb
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun hb i)
  · intro b hb i j
    have hs' := (eqs b hb).ge
    by_cases h : j = i <;> simp [weight,MultiBox.ceiling,hs',h]
  · intro i
    rw [← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos,hpow]
  · intro i
    rw [← pow_mul,Nat.mul_comm,pow_mul,hpow,one_pow]
  · intro i
    simpa using BoxTriangle.triangular_pow p s i 1
  · intro b hb i j hne
    rw [atom_single]
    simp only [t,forward,add_sub_cancel_left]
    exact BoxEdge.other p s (eqs b hb) i j hne
  · intro b hb i
    rw [atom_single,atom_single]
    simp only [t,forward,add_sub_cancel_left]
    exact BoxEdge.edge p s (eqs b hb) i

end RankCriteria.PolynomialProjection

end
