-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LayerPairing
public import RankCriteria.StrictPowers
public import RankCriteria.PolyImage
public import RankCriteria.PolySide

@[expose] public section
noncomputable section

namespace RankCriteria.PolySegment

open Module

open LayerDimensions Planes
variable {R : Type*} [CommRing R]

private theorem crossed (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R] [Infinite k]
    (T : Type*) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]
    {c : ℕ} (I : Ideal R) (i j m s : ℕ) (hs : s ≤ m) (hz : I^(i+j+m+1) = ⊥)
    (z : Fin (c+1) → I)
    (htop : LinearIndependent k (fun b : Sym (Fin (c+1)) (i+j+m) => PolyImage.mon z b)) :
    let t := widths k I (⊤ : Submodule R T)
    (c+(i+j)).choose (i+j) ≤ t (s+i) * t (s+j) := by
  let F := LayerPairing.action k T I i j ((z 0).val ^ m)
  have hF (a b v) : F a b v = ((z 0).val^m * (a.val*b.val)) • v := by rfl
  have hG (a b v) : F.flip a b v = ((z 0).val^m * (a.val*b.val)) • v := by
    rw [mul_comm a.val b.val]
    exact hF b a v
  refine (PolyImage.lower I i j m z htop F hF).trans ((FourRank.inequality F).trans ?_)
  exact Nat.mul_le_mul (PolySide.upper I i j m s hs hz (z 0) F hF)
    (PolySide.upper I j i m s hs (by rwa [Nat.add_comm j i]) (z 0) F.flip hG)

private theorem square (n r e : ℕ) (h : (r+1) * ⌈2 * Real.sqrt e⌉₊ ≤ 2*n) :
    (r+1)^2 * e ≤ n^2 := by
  have hr : ((r+1 : ℕ) : ℝ) * (⌈2 * Real.sqrt e⌉₊ : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 * Real.sqrt e))
    (show (0 : ℝ) ≤ ((r+1 : ℕ) : ℝ) by positivity)
  have hs : ((r+1 : ℕ) : ℝ) * Real.sqrt e ≤ n := by linarith only [hr,hm]
  have hw := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hw
  exact_mod_cast hw

/-- Lift the polynomial generators to the ideal. Only independence
of the top-degree products is needed. -/
theorem estimate (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R] [Infinite k]
    (T : Type*) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]
    {c : ℕ} (I : Ideal R) (r : ℕ) (hr : I^r ≠ ⊥) (hz : I^(r+1) = ⊥)
    (z : Fin (c+1) → I)
    (htop : LinearIndependent k (fun b : Sym (Fin (c+1)) r => PolyImage.mon z b)) :
    let t := widths k I (⊤ : Submodule R T)
    (∀ a ≤ r, ∀ b ≤ r,
      let i := min (a+b) (r+r-(a+b))
      (c+i).choose i ≤ t a * t b) ∧
    (r+1)^2 * (c+r).choose r ≤ (finrank k T)^2 := by
  intro t
  have main (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
      let i := min (a+b) (r+r-(a+b))
      (c+i).choose i ≤ t a * t b := by
    let s := a+b-r
    let i := a-s
    let j := b-s
    let m := r-(i+j)
    have he : i+j+m = r := by unfold m; unfold i j s; omega
    have hs : s ≤ m := by unfold m; unfold i j s; omega
    have h := crossed k T I i j m s hs (by rwa [he]) z (by rwa [he])
    have ha' : s+i = a := by unfold i s; omega
    have hb' : s+j = b := by unfold j s; omega
    have hi : i+j = min (a+b) (r+r-(a+b)) := by unfold i j s; omega
    rw [ha',hb',hi] at h
    exact h
  refine ⟨fun a ha b hb => main a b ha hb,?_⟩
  obtain ⟨h0,hend,hdec⟩ := StrictPowers.strict k T I r hr hz
  let d := fun i => finrank k (radical k I (⊤ : Submodule R T) i)
  have hprod (i) (hi : i ≤ r) :
      (c+r).choose r ≤ LayerSum.width d i (r+1-r) * LayerSum.width d (r-i) (r+1-r) := by
    have h := main i (r-i) hi (by omega)
    dsimp only at h
    rw [show min (i+(r-i)) (r+r-(i+(r-i))) = r by omega] at h
    rw [show r+1-r = 1 by omega]
    exact h
  have h := LayerSum.estimate r r (r+1) 0 le_rfl (by simp) (by omega) d hdec hend _ hprod
  rw [Nat.mul_zero,Nat.add_zero] at h
  exact square _ _ _ (h.trans (Nat.mul_le_mul_left 2 h0.le))

end RankCriteria.PolySegment

end
