-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LayerPairing
public import RankCriteria.StrictPowers

@[expose] public section
noncomputable section

namespace RankCriteria.LayerBounds

open Module

open LayerDimensions
variable {R : Type*} [CommRing R]

private theorem interval (d : ℕ → ℕ) (r : ℕ) (hd : ∀ i ≤ r, d (i+1) < d i)
    (i w : ℕ) (hw : i+w ≤ r+1) :
    (∑ a ∈ Finset.range w, (d (i+a) - d (i+a+1))) = LayerSum.width d i w := by
  unfold LayerSum.width
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    have hdec (j : ℕ) (h : i+j ≤ r+1) : d (i+j) ≤ d i := by
      induction j with
      | zero => simp
      | succ j ih =>
        exact (hd (i+j) (by omega)).le.trans (ih (by omega))
    have h := hdec w (by omega)
    have h' := hd (i+w) (by omega)
    exact Nat.sub_add_sub_cancel h h'.le

/-- Window bounds on the consecutive layers of a faithful module.
The dimension at exponent zero is that of the unital algebra. -/
theorem estimate (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R] [Infinite k]
    (T : Type*) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]
    (I : Ideal R) (r : ℕ) (hr : I^r ≠ ⊥) (hz : I^(r+1) = ⊥) :
    let t := widths k I (⊤ : Submodule R T)
    let e := fun l => finrank k ↥(I^l)
    let b := fun l i => ∑ a ∈ Finset.range (r+1-l), t (i+a)
    (∀ l ≤ r, (∀ i ≤ l, e l ≤ b l i * b l (l-i)) ∧
      ∀ q ρ : ℕ, r+1 = q*(r+1-l) + ρ → ρ < r+1-l →
        q * ⌈2 * Real.sqrt (e l)⌉₊ + 2*ρ ≤ 2 * finrank k T) ∧
    (∀ i ≤ r, e r ≤ t i * t (r-i)) ∧
    ((r+1 : ℕ) : ℝ) * Real.sqrt (e r) ≤ finrank k T := by
  intro t e b
  let d := fun i => finrank k (radical k I (⊤ : Submodule R T) i)
  obtain ⟨h0,hend,hdec⟩ := StrictPowers.strict k T I r hr hz
  have hp (l : ℕ) (hl : l ≤ r) (i) (hi : i ≤ l) :
      e l ≤ LayerSum.width d i (r+1-l) * LayerSum.width d (l-i) (r+1-l) := by
    have h := LayerPairing.paired k T I i (l-i) (r+1-l) (by rwa [show i+(l-i)+(r+1-l) = r+1 by omega])
    rw [show i+(l-i) = l by omega] at h
    exact h
  have hq (l) (hl : l ≤ r) (q ρ : ℕ) (he : r+1 = q*(r+1-l) + ρ) (hρ : ρ < r+1-l) :
      q * ⌈2 * Real.sqrt (e l)⌉₊ + 2*ρ ≤ 2 * finrank k T := by
    rw [← h0]
    exact LayerSum.estimate r l q ρ hl he hρ d hdec hend (e l) (hp l hl)
  refine ⟨fun l hl => ⟨?_,hq l hl⟩,?_,?_⟩
  · intro i hi
    have hb (j) (hj : j ≤ l) : b l j = LayerSum.width d j (r+1-l) :=
      interval d r hdec j _ (by omega)
    rw [hb i hi,hb (l-i) (by omega)]
    exact hp l hl i hi
  · intro i hi
    have h := hp r le_rfl i hi
    rw [show r+1-r = 1 by omega] at h
    exact h
  · have h := hq r le_rfl (r+1) 0 (by simp) (by omega)
    rw [Nat.mul_zero,Nat.add_zero] at h
    have hr' : ((r+1 : ℕ) : ℝ) * (⌈2 * Real.sqrt (e r)⌉₊ : ℝ) ≤ 2 * (finrank k T : ℝ) := by
      exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 * Real.sqrt (e r)))
      (show (0 : ℝ) ≤ ((r+1 : ℕ) : ℝ) by positivity)
    linarith only [hr',hm]

end RankCriteria.LayerBounds

end
