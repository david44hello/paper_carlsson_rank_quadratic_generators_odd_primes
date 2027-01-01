-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.DerivativeClosure

open Module

open MvPolynomial
variable {k ι : Type*} [Field k]

private theorem correction
    (D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (u : ι → k) (h : ∀ i, D (X i) = C (u i))
    (S : Submodule k (MvPolynomial ι k))
    (l : List ι) (i : ι) (G : MvPolynomial ι k)
    (hG : ∀ m : List ι, m.length = l.length →
      (m.map (X (R := k))).prod * G ∈ S) :
    X i * D (l.map (X (R := k))).prod * G ∈ S := by
  induction l generalizing G with
  | nil =>
    simp
  | cons j l ih =>
    let P : MvPolynomial ι k := (l.map (X (R := k))).prod
    have hrest : X i * D P * (X j * G) ∈ S := by
      apply ih (X j * G)
      intro m hm
      have hmem := hG (j :: m) (by simp only [List.length_cons, hm])
      rw [List.map_cons, List.prod_cons] at hmem
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hmem
    have hfirst : X i * P * G ∈ S := by
      simpa only [List.map_cons, List.prod_cons] using hG (i :: l) rfl
    have hscalar : C (u j) * (X i * P * G) ∈ S := by
      have hs := S.smul_mem (u j) hfirst
      rw [Algebra.smul_def] at hs
      exact hs
    have heq : X i * D (X j * P) * G =
        X i * D P * (X j * G) + C (u j) * (X i * P * G) := by
      rw [D.leibniz, h j]
      simp only [smul_eq_mul]
      ring
    rw [List.map_cons, List.prod_cons]
    change X i * D (X j * P) * G ∈ S
    rw [heq]
    exact S.add_mem hrest hscalar

theorem iterate (D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k))
    (u : ι → k) (h : ∀ i, D (X i) = C (u i))
    (S : Submodule k (MvPolynomial ι k)) (hS : ∀ i, ∀ F ∈ S, X i * D F ∈ S)
    (F : MvPolynomial ι k) (hF : F ∈ S) (l : List ι) :
    (l.map (X (R := k))).prod * ((D.toLinearMap ^ l.length) F) ∈ S := by
  suffices hall : ∀ (n : ℕ) (m : List ι), m.length = n →
      (m.map (X (R := k))).prod * ((D.toLinearMap ^ n) F) ∈ S by
    exact hall l.length l rfl
  intro n
  induction n with
  | zero =>
    intro m hm
    cases m with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul, pow_zero]
      exact hF
    | cons i t =>
      simp at hm
  | succ n ih =>
    intro m hm
    cases m with
    | nil =>
      simp at hm
    | cons i t =>
      have ht : t.length = n := Nat.succ.inj hm
      let P : MvPolynomial ι k := (t.map (X (R := k))).prod
      let G : MvPolynomial ι k := (D.toLinearMap ^ n) F
      have htotal : X i * D (P * G) ∈ S :=
        hS i _ (ih t ht)
      have hcorr : X i * D P * G ∈ S :=
        correction D u h S t i G (fun m he => ih m (he.trans ht))
      have heq : X i * D (P * G) - X i * D P * G =
          X i * P * D G := by
        rw [D.leibniz]
        simp only [smul_eq_mul]
        ring
      have hsub := S.sub_mem htotal hcorr
      rw [heq] at hsub
      rw [List.map_cons, List.prod_cons, pow_succ']
      exact hsub

end RankCriteria.DerivativeClosure

end
