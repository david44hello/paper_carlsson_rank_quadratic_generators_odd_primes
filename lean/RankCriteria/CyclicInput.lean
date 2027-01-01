-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicInput

open Module

variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [Infinite k] [Fintype ι]

private theorem avoid_submodules {α : Type*} [Fintype α]
    (U : Submodule k V) (S : α → Submodule k V)
    (h : ∀ i, ∃ v ∈ U, v ∉ S i) :
    ∃ u ∈ U, ∀ i, u ∉ S i := by
  classical
  suffices hs : ∀ s : Finset α, ∃ u ∈ U, ∀ i ∈ s, u ∉ S i by
    obtain ⟨u, hu, hu'⟩ := hs Finset.univ
    exact ⟨u, hu, fun i => hu' i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, U.zero_mem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hu'⟩ := ih
    obtain ⟨v, hv, hv'⟩ := h i
    have hb : ∀ j : α, ∃ c : k,
        (∃ t : k, u + t • v ∈ S j) → u + c • v ∈ S j := by
      intro j
      by_cases hj : ∃ t : k, u + t • v ∈ S j
      · obtain ⟨t, ht⟩ := hj
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h' => (hj h').elim⟩
    choose c hc using hb
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert i s).image c)
    refine ⟨u + t • v, U.add_mem hu (U.smul_mem t hv), ?_⟩
    intro j hj hbad
    have hne : t ≠ c j := by
      intro heq
      exact ht (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)
    have hdiff : (t - c j) • v ∈ S j := by
      have hd := (S j).sub_mem hbad (hc j ⟨t, hbad⟩)
      rw [show u + t • v - (u + c j • v) = (t - c j) • v by
        rw [sub_smul]
        abel] at hd
      exact hd
    have hvj : v ∈ S j := by
      have hd := (S j).smul_mem (t - c j)⁻¹ hdiff
      rwa [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hd
    rcases Finset.mem_insert.mp hj with hji | hjs
    · subst j
      exact hv' hvj
    · apply hu' j hjs
      simpa using (S j).sub_mem hbad ((S j).smul_mem t hvj)

private def orbitKernel (b : R) (T : V →ₗ[k] L) : Submodule k V where
  carrier := {z | ∀ r : R, T (b • r • z) = 0}
  zero_mem' := by
    intro r
    simp
  add_mem' := by
    intro v w hv hw r
    change ∀ r : R, T (b • r • v) = 0 at hv
    change ∀ r : R, T (b • r • w) = 0 at hw
    rw [smul_add, smul_add, map_add, hv r, hw r, zero_add]
  smul_mem' := by
    intro c v hv r
    change ∀ r : R, T (b • r • v) = 0 at hv
    rw [← IsScalarTower.algebraMap_smul R c v,
      ← mul_smul r (algebraMap k R c) v]
    exact hv (r * algebraMap k R c)

private theorem outside_orbitKernel (U : Submodule k V)
    (hgen : ∀ S : Submodule k V, U ≤ S → (∀ a : R, ∀ z ∈ S, a • z ∈ S) → S = ⊤)
    (b : R) (T : V →ₗ[k] L) (hT : ∃ z : V, T (b • z) ≠ 0) :
    ∃ u ∈ U, u ∉ orbitKernel b T := by
  by_contra hn
  have hle : U ≤ orbitKernel b T := by
    intro u hu
    by_contra hu'
    exact hn ⟨u, hu, hu'⟩
  have htop : orbitKernel b T = ⊤ := by
    apply hgen _ hle
    intro a z hz
    change ∀ r : R, T (b • r • z) = 0 at hz
    change ∀ r : R, T (b • r • (a • z)) = 0
    intro r
    rw [← mul_smul r a z]
    exact hz (r * a)
  obtain ⟨z, hz⟩ := hT
  have hmem : z ∈ orbitKernel b T := by
    rw [htop]
    exact Submodule.mem_top
  change ∀ r : R, T (b • r • z) = 0 at hmem
  apply hz
  simpa only [one_smul] using hmem (1 : R)

/-- One element of the generating subspace suffices for all components
and all nonvanishing tests, even before forming a quotient. -/
theorem select (U : Submodule k V)
    (hgen : ∀ S : Submodule k V, U ≤ S → (∀ a : R, ∀ z ∈ S, a • z ∈ S) → S = ⊤)
    (x : R) (q : ℕ) (e : ι → R) (he : ∀ i, ∃ z : V, e i • z ≠ 0)
    (ψ : V →ₗ[k] W) (hq : ∀ z, ψ (x^q • z) = 0) :
    ∃ u ∈ U, (∀ i, e i • u ≠ 0) ∧ ∀ (a : ℕ) (i : ι),
      (∃ z : V, ψ (x^a • e i • z) ≠ 0) → ∃ r : R, ψ (x^a • e i • r • u) ≠ 0 := by
  classical
  let active : Fin q × ι → Prop :=
    fun p => ∃ z : V, ψ ((x ^ p.1.val * e p.2) • z) ≠ 0
  let S : (ι ⊕ {p : Fin q × ι // active p}) → Submodule k V :=
    Sum.elim
      (fun i => orbitKernel (e i) (LinearMap.id : V →ₗ[k] V))
      (fun p => orbitKernel (x ^ p.val.1.val * e p.val.2) ψ)
  have hs : ∀ j, ∃ u ∈ U, u ∉ S j := by
    rintro (i | p)
    · exact outside_orbitKernel U hgen (e i)
        (LinearMap.id : V →ₗ[k] V) (he i)
    · exact outside_orbitKernel U hgen (x ^ p.val.1.val * e p.val.2)
        ψ p.property
  obtain ⟨u, hu, huS⟩ := avoid_submodules U S hs
  refine ⟨u, hu, ?_, ?_⟩
  · intro i hi
    apply huS (Sum.inl i)
    change ∀ r : R, e i • r • u = 0
    intro r
    rw [← mul_smul, mul_comm, mul_smul, hi, smul_zero]
  · intro a i hai
    obtain ⟨z, hz⟩ := hai
    have ha : a < q := by
      by_contra hlt
      have hle : q ≤ a := Nat.le_of_not_gt hlt
      have hpow : x ^ a = x ^ q * x ^ (a - q) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      apply hz
      rw [hpow, mul_smul]
      exact hq _
    let p : Fin q × ι := (⟨a, ha⟩, i)
    have hp : active p := by
      refine ⟨z, ?_⟩
      change ψ ((x ^ a * e i) • z) ≠ 0
      rw [mul_smul]
      exact hz
    by_contra hn
    apply huS (Sum.inr ⟨p, hp⟩)
    change ∀ r : R, ψ ((x ^ a * e i) • r • u) = 0
    intro r
    rw [mul_smul]
    by_contra hbad
    exact hn ⟨r, hbad⟩

end RankCriteria.CyclicInput

end
