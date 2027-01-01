-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TraceSplit
public import RankCriteria.RowExact
public import RankCriteria.OrbitSelector
public import RankCriteria.TwistTrace
public import RankCriteria.OrbitOperators
public import RankCriteria.BoxShift

@[expose] public section
noncomputable section

namespace RankCriteria.FreeRows

open Module

open MultiBox OrbitOperators PairAction GradedDescent
variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {R C : Type*} [CommRing R] [Algebra (ZMod p) R] [CharP R p]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]

private theorem differences {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (M : ι → End (ZMod p) V) (hm : ∀ i j, Commute (M i) (M j))
    (hM : ∀ i, M i ^ p = 1) :
    (∀ i j, Commute (M i - 1) (M j - 1)) ∧ (∀ i, (M i-1)^p = 0) ∧
    ∀ (T : End (ZMod p) V) j, Commute T (M j) → Commute T (M j - 1) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    change (M i-1)*(M j-1) = (M j-1)*(M i-1)
    simp only [sub_mul,mul_sub,one_mul,mul_one,(hm i j).eq]
    abel
  · intro i
    calc
      (M i-1)^p = (M i-1)^(p-1)*(M i-1) := by
        rw [← pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      _ = 0 := by rw [CyclicNorm.norm p,geom_sum_mul,hM,sub_self]
  · intro T j h
    exact h.sub_right (Commute.one_right _)

theorem acyclic (s : ℕ) (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (e : Basis ((ι → ZMod p) × Ω) (ZMod p) C)
    (hfree : ∀ i x, back (p := p) C J y i (e x) = e (x.1 - Pi.single i 1, x.2)) :
    exactRows p (fun i => twist (forward p s i) (back (p := p) C J y i) - 1) := by
  letI : Nonempty (Box p s ι) := ⟨MultiBox.zero p s ι⟩
  let t := fun i : ι => forward p s i
  let f := back (p := p) C J y
  let M := fun i => twist (t i) (f i)
  let L := fun i => M i - 1
  have ht (i : ι) : t i ^ p = 1 := by
    unfold t forward
    rw [add_pow_char_of_commute p (Commute.one_left _),BoxShift.power,add_zero,one_pow]
  have htf (i j : ι) : Commute (t i) (t j) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right (BoxShift.commute p s i j))
  have hf (i : ι) : f i ^ p = 1 := by
    have h (n : ℕ) (c : C) : (f i ^ n) c = ((1+(y i).val)^(p-1))^n • c := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',pow_succ' _ n,mul_smul]
        change ((1+(y i).val)^(p-1)) • (f i ^ n) c = _
        rw [ih]
    have hp : (1+(y i).val)^p = 1 := by
      rw [add_pow_char_of_commute p (Commute.one_left _),hn i,add_zero,one_pow]
    apply LinearMap.ext
    intro c
    rw [h,← pow_mul,Nat.mul_comm,pow_mul,hp,one_pow,one_smul]
    rfl
  have hfc (i j : ι) : Commute (f i) (f j) := by
    change f i * f j = f j * f i
    apply LinearMap.ext
    intro c
    exact smul_comm ((1+(y i).val)^(p-1)) ((1+(y j).val)^(p-1)) c
  have hm (i j : ι) : Commute (M i) (M j) := by
    change twist (t i) (f i) * twist (t j) (f j) = twist (t j) (f j) * twist (t i) (f i)
    rw [TwistTrace.compose,TwistTrace.compose,(htf i j).eq,(hfc j i).eq]
  obtain ⟨hc,hnil,hsub⟩ := differences M hm (fun i => TwistTrace.order p (t i) (f i) (ht i) (hf i))
  refine RowExact.exactness p L (Fact.out : p.Prime).two_le hc hnil ?_
  intro i
  let b := fun j (x : (ι → ZMod p) × Ω) => (x.1 - Pi.single j 1, x.2)
  let r := fun j (x : (ι → ZMod p) × Ω) => x.1 j
  have hr (l j x) : r l (b j x) = if l = j then r l x - 1 else r l x := by
    by_cases h : l = j <;> simp [r,b,h,Pi.single_apply]
  obtain ⟨P,hP,hcomm⟩ := OrbitSelector.choose p e f b hfree r hr hf i
  let W := twist (1 : Matrix (Box p s ι) (Box p s ι) (ZMod p)) P
  obtain ⟨H,hH,hcross⟩ := TraceSplit.contract p (M i) (W * M i)
    (TwistTrace.trace p (t i) (ht i) (f i) P hP)
  refine ⟨H,hH,?_⟩
  intro j hj n
  have hW : Commute W (M j) := by
    change twist 1 P * twist (t j) (f j) = twist (t j) (f j) * twist 1 P
    rw [TwistTrace.compose,TwistTrace.compose,one_mul,mul_one,(hcomm j hj).eq]
  exact hsub _ j (hcross _ (hm i j) (hW.mul_left (hm i j)) n)

end RankCriteria.FreeRows

end
