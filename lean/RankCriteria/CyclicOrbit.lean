-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicOrbit

open Module

variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]

def annihilator (u : V) : Ideal R where
  carrier := {z | z • u = 0}
  zero_mem' := zero_smul R u
  add_mem' := by intro x y hx hy; change (x+y) • u = 0; rw [add_smul,hx,hy,zero_add]
  smul_mem' := by intro x y hy; change (x*y) • u = 0; rw [mul_smul,hy,smul_zero]

theorem evaluation (u : V) :
    let I : Ideal R := annihilator u
    let π := Ideal.Quotient.mkₐ k I
    ∃ A : (R ⧸ I) →ₗ[k] V, Function.Injective A ∧
      (∀ r, A (π r) = r • u) ∧ ∀ r t, A (π r * t) = r • A t := by
  intro I π
  let f : R →ₗ[R] V :=
    { toFun := fun r => r • u
      map_add' := fun a b => add_smul a b u
      map_smul' := fun a b => mul_smul a b u }
  have hf : I ≤ LinearMap.ker f := by
    intro z hz
    exact hz
  let A : (R ⧸ I) →ₗ[k] V :=
    (Submodule.liftQ I f hf).restrictScalars k
  have hA (r : R) : A (π r) = r • u := by
    rfl
  have hπ : Function.Surjective π := by
    change Function.Surjective (Ideal.Quotient.mk I)
    apply Ideal.Quotient.mk_surjective
  refine ⟨A, ?_, hA, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, rfl⟩ := hπ y
    rw [hA, hA] at hxy
    have hmem : a - b ∈ I := by
      change (a - b) • u = 0
      rw [sub_smul, hxy, sub_self]
    apply sub_eq_zero.mp
    rw [← map_sub]
    change Ideal.Quotient.mk I (a - b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  · intro r t
    obtain ⟨s, rfl⟩ := hπ t
    rw [← map_mul, hA, hA, mul_smul]

theorem character (u : V) (e : R) (he : e * e = e) (hv : e • u ≠ 0)
    (ε : R →ₐ[k] k) (hn : ∀ z, ε z = 0 → IsNilpotent (e*z)) :
    let I : Ideal R := annihilator u
    let π := Ideal.Quotient.mkₐ k I
    ∃ χ : (R ⧸ I) →ₐ[k] k, ∀ r, χ (π r) = ε r := by
  intro I π
  have hker : ∀ z ∈ I, ε z = 0 := by
    intro z hz
    change z • u = 0 at hz
    by_contra h
    let w : R := 1 - (ε z)⁻¹ • z
    have hw : ε w = 0 := by
      dsimp only [w]
      rw [map_sub, map_one, map_smul, smul_eq_mul, inv_mul_cancel₀ h, sub_self]
    have hwu : w • u = u := by
      dsimp only [w]
      rw [sub_smul, one_smul, smul_assoc, hz, smul_zero, sub_zero]
    have hfix : (e * w) • (e • u) = e • u := by
      rw [← mul_smul, mul_right_comm e w e, he, mul_smul, hwu]
    have hpow : ∀ n : ℕ, (e * w) ^ n • (e • u) = e • u := by
      intro n
      induction n with
      | zero => rw [pow_zero, one_smul]
      | succ n ih => rw [pow_succ, mul_smul, hfix, ih]
    obtain ⟨n, hn'⟩ := hn w hw
    apply hv
    calc
      e • u = (e * w) ^ n • (e • u) := (hpow n).symm
      _ = 0 := by rw [hn', zero_smul]
  refine ⟨Ideal.Quotient.liftₐ I ε (by intro z hz; exact hker z hz), ?_⟩
  intro r
  rfl

end RankCriteria.CyclicOrbit

end
