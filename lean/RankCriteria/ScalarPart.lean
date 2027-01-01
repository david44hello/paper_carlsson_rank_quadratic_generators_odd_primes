-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ScalarPart

open Module

variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [Fintype ι]

def residueFree (B : L →ₗ[k] R) (e : ι → R) (ε : ι → R →ₐ[k] k) : L →ₗ[k] R :=
  B - ∑ i, ((ε i).toLinearMap.comp B).smulRight (e i)

private lemma residueFree_apply (B : L →ₗ[k] R) (e : ι → R)
    (ε : ι → R →ₐ[k] k) (y : L) :
    residueFree B e ε y = B y - ∑ i, ε i (B y) • e i := by
  unfold residueFree
  rw [LinearMap.sub_apply, LinearMap.sum_apply] <;> rfl

theorem nil (B : L →ₗ[k] R) (e : ι → R) (ε : ι → R →ₐ[k] k)
    (h1 : ∑ i, e i = 1) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (y : L) : IsNilpotent (residueFree B e ε y) := by
  have heq : residueFree B e ε y =
      ∑ i, e i * (B y - ε i (B y) • (1 : R)) := by
    rw [residueFree_apply]
    simp only [mul_sub, mul_smul_comm, mul_one, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h1, one_mul]
  have hrad (t : R) : t ∈ (⊥ : Ideal R).radical ↔ IsNilpotent t := by
    change (∃ n : ℕ, t ^ n ∈ (⊥ : Ideal R)) ↔ ∃ n : ℕ, t ^ n = 0
    simp only [Ideal.mem_bot]
  rw [heq, ← hrad]
  apply Submodule.sum_mem
  intro i _
  rw [hrad]
  apply hn
  rw [map_sub, Algebra.smul_def, mul_one, AlgHom.commutes]
  exact sub_self _

theorem agree (B : L →ₗ[k] R) (e : ι → R) (ε : ι → R →ₐ[k] k)
    (ho : ∀ i j, i ≠ j → e i * e j = 0) (i : ι) (l : List L)
    (hl : ∀ y ∈ l, ε i (B y) = 0) :
    e i * (l.map B).prod = e i * (l.map (residueFree B e ε)).prod := by
  classical
  induction l with
  | nil => rfl
  | cons y l ih =>
    have hy : ε i (B y) = 0 := hl y (by simp)
    have ht : ∀ z ∈ l, ε i (B z) = 0 := by
      intro z hz
      exact hl z (List.mem_cons_of_mem _ hz)
    have hsum : ∑ j, e i * (ε j (B y) • e j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i = j
      · subst j
        rw [hy, zero_smul, mul_zero]
      · rw [mul_smul_comm, ho i j hij, smul_zero]
    have hsingle : e i * residueFree B e ε y = e i * B y := by
      rw [residueFree_apply, mul_sub, Finset.mul_sum, hsum, sub_zero]
    simp only [List.map_cons, List.prod_cons]
    rw [mul_left_comm (e i) (B y), ih ht, ← mul_left_comm (e i) (B y),
      ← mul_assoc, ← hsingle, mul_assoc]

end RankCriteria.ScalarPart

end
