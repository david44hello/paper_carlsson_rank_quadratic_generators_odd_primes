-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.MovingKernel

open Module

variable {k L Q C : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]

def moves (Z : L →ₗ[k] Q →ₗ[k] C) : Prop :=
  ∃ v : L, v ≠ 0 ∧ ∃ t : Q, Z v t = 0 ∧ ∃ w : L, Z w t ≠ 0

def transposed (Z : L →ₗ[k] Q →ₗ[k] C) : L →ₗ[k] Dual k C →ₗ[k] Dual k Q where
  toFun v := (Z v).dualMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma mem_range_of_not_moves_transposed
    (Z : L →ₗ[k] Q →ₗ[k] C) (h : ¬ moves (transposed Z))
    {v : L} (hv : v ≠ 0) (w : L) (x : Q) :
    Z w x ∈ LinearMap.range (Z v) := by
  let R := LinearMap.range (Z v)
  let b := Module.finBasis k (C ⧸ R)
  have hq : R.mkQ (Z w x) = 0 := by
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    let φ : Dual k C := (b.coord i).comp R.mkQ
    have he : transposed Z v φ = 0 := by
      apply LinearMap.ext
      intro y
      change b.coord i (R.mkQ (Z v y)) = 0
      have hm : Z v y ∈ LinearMap.ker R.mkQ := by
        rw [Submodule.ker_mkQ]
        exact ⟨y, rfl⟩
      rw [LinearMap.mem_ker.mp hm, map_zero]
    have he' : transposed Z w φ = 0 := by
      by_contra hn
      exact h ⟨v, hv, φ, he, w, hn⟩
    exact DFunLike.congr_fun he' x
  have hm : Z w x ∈ LinearMap.ker R.mkQ :=
    LinearMap.mem_ker.mpr hq
  rw [Submodule.ker_mkQ] at hm
  exact hm

private lemma range_section (A : Q →ₗ[k] C) :
    ∃ s : LinearMap.range A →ₗ[k] Q,
      ∀ t : LinearMap.range A, A (s t) = (t : C) := by
  let b := Module.finBasis k (LinearMap.range A)
  have he : ∀ i, ∃ x : Q, A x = (b i : C) :=
    fun i => (b i).property
  choose u hu using he
  let s := b.constr k u
  have hs : A.comp s = (LinearMap.range A).subtype := by
    apply b.ext
    intro i
    change A (b.constr k u (b i)) = (b i : C)
    rw [Basis.constr_basis]
    exact hu i
  exact ⟨s, fun t => DFunLike.congr_fun hs t⟩

private lemma exists_independent_pair (hL : 1 < finrank k L) :
    ∃ v w : L, v ≠ 0 ∧ ∀ c : k, w - c • v ≠ 0 := by
  let b := Module.finBasis k L
  let i : Fin (finrank k L) := ⟨0, by omega⟩
  let j : Fin (finrank k L) := ⟨1, hL⟩
  have hij : i ≠ j := by
    intro he
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val he
    exact Nat.zero_ne_one h01
  refine ⟨b i, b j, b.ne_zero i, ?_⟩
  intro c he
  have hc := congrArg (fun z : L => b.repr z j) (sub_eq_zero.mp he)
  simp [Finsupp.single_apply, hij, Ne.symm hij] at hc

theorem either [IsAlgClosed k] (Z : L →ₗ[k] Q →ₗ[k] C)
    (hne : ∀ v, v ≠ 0 → Z v ≠ 0) (hL : 1 < finrank k L) :
    moves Z ∨ moves (transposed Z) := by
  by_cases hd : moves (transposed Z)
  · exact Or.inr hd
  left
  obtain ⟨v, w, hv, hw⟩ := exists_independent_pair hL
  obtain ⟨x, hx⟩ : ∃ x : Q, Z v x ≠ 0 := by
    by_contra! h
    apply hne v hv
    apply LinearMap.ext
    intro y
    exact h y
  let R := LinearMap.range (Z v)
  haveI : Nontrivial R := by
    refine ⟨⟨(Z v).rangeRestrict x, 0, ?_⟩⟩
    intro he
    exact hx (congrArg (fun t : R => (t : C)) he)
  obtain ⟨s, hs⟩ := range_section (Z v)
  let B : Q →ₗ[k] R :=
    (Z w).codRestrict R (fun y =>
      mem_range_of_not_moves_transposed Z hd hv w y)
  let T : Module.End k R := B.comp s
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨t, ht⟩ := hc.exists_hasEigenvector
  have het : T t = c • t := Module.End.mem_eigenspace_iff.mp ht.1
  have hwt : Z w (s t) = c • (t : C) :=
    congrArg (fun u : R => (u : C)) het
  refine ⟨w - c • v, hw c, s t, ?_, v, ?_⟩
  · rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hwt, hs t, sub_self]
  · rw [hs t]
    intro he
    exact ht.2 (Subtype.ext he)

end RankCriteria.MovingKernel

end
