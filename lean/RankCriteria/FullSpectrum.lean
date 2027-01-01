-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section

namespace RankCriteria.FullSpectrum

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
  [FiniteDimensional k T]

private theorem charmatrix_as_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι k) :
    A.charmatrix =
      (Polynomial.X : Polynomial k) • (1 : Matrix ι ι (Polynomial k)) -
        A.map Polynomial.C := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;>
    simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, hij]

private theorem matrix_charpoly_add_of_mul_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι k) (h : A * B = 0) :
    (Polynomial.X : Polynomial k) ^ Fintype.card ι * (A + B).charpoly =
      A.charpoly * B.charpoly := by
  have hm :
      A.map (Polynomial.C : k →+* Polynomial k) * B.map Polynomial.C = 0 := by
    apply Matrix.ext
    intro i j
    have hij := congrArg (fun M : Matrix ι ι k => Polynomial.C (M i j)) h
    simpa [Matrix.mul_apply, map_sum] using hij
  have ha :
      (A + B).map (Polynomial.C : k →+* Polynomial k) =
        A.map Polynomial.C + B.map Polynomial.C := by
    apply Matrix.ext
    intro i j
    simp
  have hc :
      A.charmatrix * B.charmatrix =
        (Polynomial.X : Polynomial k) • (A + B).charmatrix := by
    simp only [charmatrix_as_smul, ha, sub_mul, mul_sub, hm,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_add]
    abel
  unfold Matrix.charpoly
  rw [← Matrix.det_mul, hc, Matrix.det_smul]

theorem charpoly_add_of_mul_eq_zero (A B : Module.End k T)
    (h : A * B = 0) :
    (Polynomial.X : Polynomial k) ^ Module.finrank k T *
        LinearMap.charpoly (A + B) =
      LinearMap.charpoly A * LinearMap.charpoly B := by
  classical
  let b := Module.finBasis k T
  have hm : LinearMap.toMatrix b b A * LinearMap.toMatrix b b B = 0 := by
    rw [← LinearMap.toMatrix_mul, h, map_zero]
  have hc := matrix_charpoly_add_of_mul_eq_zero _ _ hm
  rw [← map_add] at hc
  simpa only [LinearMap.charpoly_toMatrix, Fintype.card_fin] using hc

private theorem end_charpoly_mul_comm (A B : Module.End k T) :
    LinearMap.charpoly (A * B) = LinearMap.charpoly (B * A) := by
  classical
  let b := Module.finBasis k T
  have h := Matrix.charpoly_mul_comm
    (LinearMap.toMatrix b b A) (LinearMap.toMatrix b b B)
  simpa only [← LinearMap.toMatrix_mul, LinearMap.charpoly_toMatrix] using h

theorem charpoly_sub_one_eq (x z K Y : Module.End k T)
    (hxz : x * z = 0) (hzx : z * x = 0)
    (hcomm : (x * K - K * x) - (z * Y - Y * z) = 1) :
    LinearMap.charpoly (x * K + Y * z - 1) =
      LinearMap.charpoly (x * K + Y * z) := by
  have he : x * K + Y * z - 1 = K * x + z * Y := by
    rw [← hcomm]
    abel
  have h₁ : Y * z * (x * K) = 0 := by
    rw [mul_assoc Y z, ← mul_assoc z, hzx, zero_mul, mul_zero]
  have h₂ : K * x * (z * Y) = 0 := by
    rw [mul_assoc K x, ← mul_assoc x, hxz, zero_mul, mul_zero]
  rw [he]
  apply mul_left_cancel₀ (pow_ne_zero (Module.finrank k T)
    (show (Polynomial.X : Polynomial k) ≠ 0 from Polynomial.X_ne_zero))
  rw [charpoly_add_of_mul_eq_zero _ _ h₂,
    add_comm (x * K) (Y * z), charpoly_add_of_mul_eq_zero _ _ h₁,
    end_charpoly_mul_comm K x, end_charpoly_mul_comm z Y, mul_comm]

theorem rootMultiplicity_charpoly_sub_one (P : Module.End k T) (a : k) :
    Polynomial.rootMultiplicity a (LinearMap.charpoly (P - 1)) =
      Polynomial.rootMultiplicity (a + 1) (LinearMap.charpoly P) := by
  have hs :
      LinearMap.charpoly (P - (1 : k) • (1 : Module.End k T)) =
        (LinearMap.charpoly P).comp
          (Polynomial.X + Polynomial.C (1 : k)) := by
    apply LinearMap.charpoly_sub_smul
  rw [one_smul] at hs
  have hX :
      (Polynomial.X : Polynomial k) + Polynomial.C (1 : k) =
        Polynomial.C (1 : k) * Polynomial.X + Polynomial.C (1 : k) := by
    simp
  rw [hs, hX, Polynomial.rootMultiplicity_comp_C_mul_X_add_C] <;> simp

theorem fullSpectrum {p : ℕ} [Fact p.Prime] [CharP k p]
    (x z K Y : Module.End k T)
    (hxz : x * z = 0) (hzx : z * x = 0)
    (hcomm : (x * K - K * x) - (z * Y - Y * z) = 1)
    (a : k) (t : ZMod p) :
    Polynomial.rootMultiplicity a (LinearMap.charpoly (x * K + Y * z)) =
      Polynomial.rootMultiplicity (a + (t.val : k))
        (LinearMap.charpoly (x * K + Y * z)) := by
  have hs (b : k) :
      Polynomial.rootMultiplicity b (LinearMap.charpoly (x * K + Y * z)) =
        Polynomial.rootMultiplicity (b + 1)
          (LinearMap.charpoly (x * K + Y * z)) := by
    have h := rootMultiplicity_charpoly_sub_one (x * K + Y * z) b
    rw [charpoly_sub_one_eq x z K Y hxz hzx hcomm] at h
    exact h
  have hn (n : ℕ) :
      Polynomial.rootMultiplicity a (LinearMap.charpoly (x * K + Y * z)) =
        Polynomial.rootMultiplicity (a + (n : k))
          (LinearMap.charpoly (x * K + Y * z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (hs (a + (n : k)))
  exact hn t.val

end RankCriteria.FullSpectrum

end
