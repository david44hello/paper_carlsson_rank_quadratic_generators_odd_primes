-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Triple
public import RankCriteria.Compress
public import RankCriteria.FullSpectrum
public import RankCriteria.Orbit

@[expose] public section
noncomputable section

namespace RankCriteria.OperatorDivisibility

open Module

open RankCriteria.Compress

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- For a family satisfying the two commutator conditions, the dimension
is divisible by the corresponding power of the characteristic. -/
theorem operator_divisibility (n : ℕ) :
    ∀ (T : Type v) [AddCommGroup T] [Module k T] [FiniteDimensional k T]
      (H V : Fin n → End k T),
      (∀ i j, H i * V j - V j * H i = if i = j then 1 else 0) →
      (∀ i j l, H i * (V j * V l - V l * V j) = 0) →
      p ^ n ∣ finrank k T := by
  induction n with
  | zero => intros; rw [pow_zero]; apply one_dvd
  | succ n ih =>
    intro T _ _ _ H V mixed order
    let P := H 0 * V 0
    have shift (a : k) (i : ZMod p) :
        P.charpoly.rootMultiplicity a = P.charpoly.rootMultiplicity (a + (i.val : k)) := by
      have comm : H 0 * V 0 - V 0 * H 0 - ((0 : End k T) * 0 - 0 * 0) = 1 := by
        simp [mixed]
      simpa [P] using FullSpectrum.fullSpectrum (p := p) (H 0) 0 (V 0) 0
        (mul_zero _) (zero_mul _) comm a i
    have hcomm (i : Fin n) : Commute P (V i.succ) := by
      have he := order 0 0 i.succ
      rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc] at he
      have hz : H 0 * V i.succ = V i.succ * H 0 := by
        apply sub_eq_zero.mp
        rw [mixed, ite_eq_right (Fin.succ_ne_zero i).symm]
      rw [hz, mul_assoc] at he
      exact he
    rw [pow_succ']
    apply (Orbit.multiplicities p (p ^ n) P shift ?_).1
    intro a
    let U := P.maxGenEigenspace a
    obtain ⟨r, hr, hproj⟩ := projection P a
    have keep (i : Fin n) := hproj _ (hcomm i)
    apply ih U (fun i => compress U r (H i.succ)) (fun i => compress U r (V i.succ))
    · intro i j
      have e := congrArg (compress U r) (mixed i.succ j.succ)
      rw [map_sub, (compress_mul U r hr _ _ (keep j)).2,
        (compress_mul U r hr _ _ (keep j)).1] at e
      simpa [apply_ite (compress U r), compress_one U r hr] using e
    · intro i j l
      have e := congrArg (compress U r) (order i.succ j.succ l.succ)
      rw [mul_sub, ← mul_assoc, ← mul_assoc, map_sub, map_zero,
        (compress_mul U r hr _ _ (keep l)).2, (compress_mul U r hr _ _ (keep j)).2,
        (compress_mul U r hr _ _ (keep j)).2, (compress_mul U r hr _ _ (keep l)).2] at e
      rw [mul_sub, ← mul_assoc, ← mul_assoc]
      exact e

/-- Triple relations with an invertible initial member give the stronger
divisibility by p to the power of the number of remaining directions. -/
theorem triple_divisibility {n : ℕ} {T : Type v} [AddCommGroup T]
    [Module k T] [FiniteDimensional k T] (Z : Fin (n + 1) → End k T) (Q : Fin n → End k T)
    (h0 : IsUnit (Z 0))
    (htriple : ∀ (i : Fin n) (j l : Fin (n + 1)),
      Z j * Q i * Z l - Z l * Q i * Z j =
        (if i.succ = l then Z j else 0) - (if i.succ = j then Z l else 0)) :
    p ^ n ∣ finrank k T := by
  obtain ⟨H, V, hc, hd⟩ := Triple.normalize Z Q h0 htriple
  exact operator_divisibility p n T H V hc hd

end RankCriteria.OperatorDivisibility

end
