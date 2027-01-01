-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Joint

@[expose] public section
noncomputable section

namespace RankCriteria.PairIntersection

open Module

open Joint
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

private theorem pairEval_line (b t : T) (ψ φ : Dual k T)
    (P : MvPolynomial (Dual k (T × Dual k T)) k) :
    ∃ R : Polynomial k, ∀ c : k,
      R.eval c = pairEval (b + c • t) (ψ + c • φ) P := by
  unfold pairEval
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C a, ?_⟩
    intro c
    simp
  | add p q ihp ihq =>
    obtain ⟨A, hA⟩ := ihp
    obtain ⟨B, hB⟩ := ihq
    refine ⟨A + B, ?_⟩
    intro c
    rw [Polynomial.eval_add, hA c, hB c, map_add]
  | mul_X p l ihp =>
    obtain ⟨A, hA⟩ := ihp
    refine ⟨A * (Polynomial.C (l (b, ψ)) +
      Polynomial.X * Polynomial.C (l (t, φ))), ?_⟩
    intro c
    have hl : l (b + c • t, ψ + c • φ) =
        l (b, ψ) + c * l (t, φ) := by
      change l ((b, ψ) + c • (t, φ)) = _
      rw [map_add, map_smul, smul_eq_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, hA c, map_mul, MvPolynomial.eval_X, hl]

theorem both [Infinite k] (x : End k T) (t : T) (φ : Dual k T) (h : φ (x t) ≠ 0)
    (b : T) (ψ : Dual k T) (P : MvPolynomial (Dual k (T × Dual k T)) k)
    (hp : pairEval b ψ P ≠ 0) :
    ∃ u : T, ∃ f : Dual k T, f (x u) ≠ 0 ∧ pairEval u f P ≠ 0 := by
  classical
  obtain ⟨R, hR⟩ := pairEval_line b t ψ φ P
  have hRne : R ≠ 0 := by
    intro hz
    apply hp
    simpa [hz] using (hR 0).symm
  let Q : Polynomial k :=
    Polynomial.C (ψ (x b)) +
    Polynomial.C (ψ (x t) + φ (x b)) * Polynomial.X +
    Polynomial.C (φ (x t)) * Polynomial.X ^ 2
  have hcoeff : Q.coeff 2 = φ (x t) := by
    simp [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hQne : Q ≠ 0 := by
    intro hz
    apply h
    rw [← hcoeff, hz]
    simp
  have hQ (c : k) :
      Q.eval c = (ψ + c • φ) (x (b + c • t)) := by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      smul_eq_mul]
    ring
  have hprod : Q * R ≠ 0 := mul_ne_zero hQne hRne
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Q * R).roots.toFinset
  have hne : (Q * R).eval c ≠ 0 := by
    intro hz
    apply hc
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod).mpr hz)
  rw [Polynomial.eval_mul, hQ c, hR c] at hne
  exact ⟨b + c • t, ψ + c • φ, mul_ne_zero_iff.mp hne⟩

end RankCriteria.PairIntersection

end
