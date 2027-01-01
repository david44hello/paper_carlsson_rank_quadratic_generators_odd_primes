-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.TripleDual

open Module

variable {k L Q C : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]

private theorem dual_ker_finrank_eq (Z : Q →ₗ[k] C)
    (hd : finrank k Q = finrank k C) :
    finrank k (LinearMap.ker Z.dualMap) = finrank k (LinearMap.ker Z) := by
  have hdim : finrank k (Module.Dual k C) = finrank k C := by
    have hid : (LinearMap.id : C →ₗ[k] C).dualMap =
        (LinearMap.id : Module.Dual k C →ₗ[k] Module.Dual k C) := by
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro x
      rfl
    have hr := LinearMap.finrank_range_dualMap_eq_finrank_range
      (LinearMap.id : C →ₗ[k] C)
    rw [hid] at hr
    simpa using hr
  have hr := LinearMap.finrank_range_dualMap_eq_finrank_range Z
  have h₁ := Z.finrank_range_add_finrank_ker
  have h₂ := Z.dualMap.finrank_range_add_finrank_ker
  rw [hr] at h₂
  exact Nat.add_left_cancel (h₂.trans (hdim.trans (hd.symm.trans h₁.symm)))

private theorem eigenspace_neg_one_le (Z : Q →ₗ[k] C) (P : C →ₗ[k] Q) :
    finrank k (Module.End.eigenspace (Z.comp P) (-1)) ≤
      finrank k (Module.End.eigenspace (P.comp Z) (-1)) := by
  let E := Module.End.eigenspace (Z.comp P) (-1)
  let F := Module.End.eigenspace (P.comp Z) (-1)
  have he (x : E) : Z (P (x : C)) = -(x : C) := by
    have hx : (x : C) ∈ Module.End.eigenspace (Z.comp P) (-1) := x.property
    rw [Module.End.mem_eigenspace_iff, LinearMap.comp_apply, neg_one_smul] at hx
    exact hx
  let f : E →ₗ[k] F := (P.comp E.subtype).codRestrict F (by
    intro x
    apply Module.End.mem_eigenspace_iff.mpr
    change P (Z (P (x : C))) = (-1 : k) • P (x : C)
    rw [he x, map_neg, neg_one_smul])
  have hi : Function.Injective f := by
    intro x y hxy
    have hp : P (x : C) = P (y : C) :=
      congrArg (fun t : F => (t : Q)) hxy
    have hz := congrArg Z hp
    rw [he x, he y, neg_inj] at hz
    exact Subtype.ext hz
  exact LinearMap.finrank_le_finrank_of_injective hi

private theorem dual_eigenspace_neg_one_le (Z : Q →ₗ[k] C) (P : C →ₗ[k] Q) :
    finrank k (Module.End.eigenspace (Z.dualMap.comp (-P.dualMap)) (-1)) ≤
      finrank k (Module.End.eigenspace (P.comp Z) 1) := by
  let A : Q →ₗ[k] Q := (P.comp Z) - LinearMap.id
  have hA : LinearMap.ker A = Module.End.eigenspace (P.comp Z) 1 := by
    ext x
    rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, one_smul]
    change (P.comp Z) x - x = 0 ↔ (P.comp Z) x = x
    exact sub_eq_zero
  have hdual : Module.End.eigenspace (Z.dualMap.comp (-P.dualMap)) (-1) ≤
      LinearMap.ker A.dualMap := by
    intro φ hφ
    have he := Module.End.mem_eigenspace_iff.mp hφ
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro x
    change φ (P (Z x) - x) = 0
    rw [map_sub, sub_eq_zero]
    have hx := congrArg (fun ψ : Module.Dual k Q => ψ x) he
    change -(φ (P (Z x))) = (-1 : k) * φ x at hx
    rw [neg_one_mul, neg_inj] at hx
    exact hx
  have hb := Submodule.finrank_mono hdual
  rw [dual_ker_finrank_eq A rfl, hA] at hb
  exact hb

theorem transfer (Z : Q →ₗ[k] C) (P : C →ₗ[k] Q) (q : ℕ) (hd : finrank k Q = finrank k C)
    (h : ∀ a : k, finrank k (Module.End.eigenspace (P.comp Z) a) ≤ q) :
    finrank k (LinearMap.ker Z) ≤ q ∧
    finrank k (LinearMap.ker Z.dualMap) ≤ q ∧
    finrank k (Module.End.eigenspace (Z.comp P) (-1)) ≤ q ∧
    finrank k (Module.End.eigenspace (Z.dualMap.comp (-P.dualMap)) (-1)) ≤ q := by
  have hker : LinearMap.ker Z ≤ Module.End.eigenspace (P.comp Z) (0 : k) := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hx, map_zero, zero_smul]
  have hz : finrank k (LinearMap.ker Z) ≤ q :=
    (Submodule.finrank_mono hker).trans (h 0)
  refine ⟨hz, ?_, (eigenspace_neg_one_le Z P).trans (h (-1)),
    (dual_eigenspace_neg_one_le Z P).trans (h 1)⟩
  rw [dual_ker_finrank_eq Z hd]
  exact hz

end RankCriteria.TripleDual

end
