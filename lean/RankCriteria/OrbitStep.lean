-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.OrbitCoefficients

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitStep

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]
    {R C : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open OrbitCoefficients

private def raisedWeight (i : ι) (b : Box p s ι) (j : ι) : ℕ :=
  weight b j + (if j = i then 1 else 0)

private lemma sum_raisedWeight (i : ι) (b : Box p s ι) :
    (∑ j, raisedWeight i b j) = (∑ j, weight b j) + 1 := by
  simp [raisedWeight, Finset.sum_add_distrib]

private lemma box_ext {a b : Box p s ι}
    (h : ∀ j, weight a j = weight b j) : a = b := by
  apply Subtype.ext
  funext j
  exact Fin.ext (h j)

private lemma lower_of_raised (i : ι) (b a : Box p s ι)
    (h : ∀ j, weight a j = raisedWeight i b j) :
    b = lower i a := by
  apply box_ext
  intro j
  change weight b j = weight a j - (if j = i then 1 else 0)
  rw [h j, raisedWeight, Nat.add_sub_cancel]

private lemma step_zero_of_not_raised (i : ι) (b a : Box p s ι)
    (h : ¬ ∀ j, weight a j = raisedWeight i b j) :
    step p s i b a = 0 := by
  change (if b = lower i a then coeff p (weight a i) else 0) = 0
  by_cases hb : b = lower i a
  · rw [if_pos hb]
    by_cases ha : weight a i = 0
    · simp [coeff, ha]
    · exfalso
      apply h
      subst b
      intro j
      change weight a j =
        (weight a j - (if j = i then 1 else 0)) + (if j = i then 1 else 0)
      symm
      apply Nat.sub_add_cancel
      by_cases hj : j = i
      · rw [if_pos hj, hj]
        exact Nat.pos_of_ne_zero ha
      · rw [if_neg hj]
        exact Nat.zero_le _
  · rw [if_neg hb]

private lemma exists_raised (i : ι) (b : Box p s ι)
    (hi : weight b i + 1 < p) (hs : (∑ j, weight b j) < s) :
    ∃ a : Box p s ι, ∀ j, weight a j = raisedWeight i b j := by
  have hlt : ∀ j, raisedWeight i b j < p := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [raisedWeight] using hi
    · have hjp : weight b j < p := (b.val j).isLt
      simpa [raisedWeight, hj] using hjp
  have hsum : (∑ j, raisedWeight i b j) ≤ s := by
    rw [sum_raisedWeight]
    omega
  refine ⟨⟨fun j => ⟨raisedWeight i b j, hlt j⟩, hsum⟩, ?_⟩
  intro j
  rfl

private lemma word_mem (J : Ideal R) (y : ι → J) (b : Box p s ι) :
    word J y b ∈ J ^ (∑ j, weight b j) := by
  suffices h : ∀ t : Finset ι,
      (∏ j ∈ t, (y j).val ^ weight b j) ∈ J ^ (∑ j ∈ t, weight b j) by
    exact h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp [Ideal.one_eq_top]
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
    refine Ideal.mul_mem_mul ?_ ih
    apply Ideal.pow_mem_pow
    exact (y j).property

private lemma word_raised (J : Ideal R) (y : ι → J)
    (i : ι) (b a : Box p s ι)
    (h : ∀ j, weight a j = raisedWeight i b j) :
    word J y a = word J y b * (y i).val := by
  calc
    word J y a =
        ∏ j, ((y j).val ^ weight b j * (if j = i then (y i).val else 1)) := by
      unfold word
      apply Finset.prod_congr rfl
      intro j _
      rw [h j, raisedWeight, pow_add]
      by_cases hj : j = i <;> simp [hj]
    _ = word J y b * (y i).val := by
      rw [Finset.prod_mul_distrib]
      simp [word]

private lemma word_mul_zero (J : Ideal R) (y : ι → J)
    (hn : ∀ i, (y i).val ^ p = 0)
    (i : ι) (b : Box p s ι) (h : ¬ weight b i + 1 < p) :
    word J y b * (y i).val = 0 := by
  have hi : weight b i < p := (b.val i).isLt
  have he : weight b i + 1 = p := by omega
  unfold word
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j => (y j).val ^ weight b j) (Finset.mem_univ i)]
  rw [mul_assoc, ← pow_succ, he, hn i, mul_zero]

private def signAt (b : Box p s ι) (j : ι) : ZMod p :=
  if weight b j = 0 then 1 else -1

private lemma multiplier_raised (i : ι) (b a : Box p s ι)
    (h : ∀ j, weight a j = raisedWeight i b j) :
    coeff p (weight a i) * multiplier a = multiplier b := by
  have hi : weight a i = weight b i + 1 := by
    simpa [raisedWeight] using h i
  have hsign : coeff p (weight a i) * signAt a i = signAt b i := by
    by_cases hb : weight b i = 0
    · simp [signAt, coeff, hi, hb]
    · have hne : weight b i + 1 ≠ 1 := by omega
      simp [signAt, coeff, hi, hb, hne]
  have hrest :
      (∏ j ∈ Finset.univ.erase i, signAt a j) =
        ∏ j ∈ Finset.univ.erase i, signAt b j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [signAt, h j, raisedWeight, hji]
  change coeff p (weight a i) * (∏ j, signAt a j) = ∏ j, signAt b j
  rw [← Finset.mul_prod_erase Finset.univ (signAt a) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (signAt b) (Finset.mem_univ i),
      ← mul_assoc, hsign, hrest]

theorem equation (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (u : C →ₗ[ZMod p] ZMod p) (hu : ∀ r ∈ J^(s+1), ∀ c, u (r • c) = 0)
    (c : C) (i : ι) :
    (lift J y u ((y i).val • c) : Box p s ι → ZMod p) =
      (step p s i).mulVec (lift J y u c) := by
  classical
  funext b
  change multiplier b * u (word J y b • ((y i).val • c)) =
    ∑ a : Box p s ι, step p s i b a * (multiplier a * u (word J y a • c))
  rw [← mul_smul]
  by_cases hex : ∃ a : Box p s ι, ∀ j, weight a j = raisedWeight i b j
  · obtain ⟨a, ha⟩ := hex
    rw [Finset.sum_eq_single a]
    · have hstep : step p s i b a = coeff p (weight a i) := by
        change (if b = lower i a then coeff p (weight a i) else 0) = _
        rw [if_pos (lower_of_raised i b a ha)]
      rw [hstep, ← mul_assoc, multiplier_raised i b a ha,
          word_raised J y i b a ha]
    · intro d _ hda
      have hd : ¬ ∀ j, weight d j = raisedWeight i b j := by
        intro hd
        apply hda
        exact box_ext (fun j => (hd j).trans (ha j).symm)
      rw [step_zero_of_not_raised i b d hd, zero_mul]
    · simp
  · trans (0 : ZMod p)
    · by_cases hi : weight b i + 1 < p
      · have hb : (∑ j, weight b j) ≤ s := b.property
        have hs : (∑ j, weight b j) = s := by
          by_contra hne
          exact hex (exists_raised i b hi (by omega))
        have hw : word J y b ∈ J ^ s := by
          have hw := word_mem J y b
          rw [hs] at hw
          exact hw
        have hmul : word J y b * (y i).val ∈ J ^ (s + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul hw (y i).property
        rw [hu _ hmul c, mul_zero]
      · rw [word_mul_zero J y hn i b hi, zero_smul, map_zero, mul_zero]
    · symm
      apply Finset.sum_eq_zero
      intro a _
      have ha : ¬ ∀ j, weight a j = raisedWeight i b j :=
        fun h => hex ⟨a, h⟩
      rw [step_zero_of_not_raised i b a ha, zero_mul]

end RankCriteria.OrbitStep

end
