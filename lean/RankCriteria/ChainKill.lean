-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ChainKill

open Module

variable {k T ι : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private lemma map_lt_of_nilpotent (U : Submodule k T) (B : End k T)
    (hU : U ≠ ⊥) (hnil : IsNilpotent B) (hstable : U ≤ U.comap B) :
    U.map B < U := by
  refine lt_of_le_of_ne (Submodule.map_le_iff_le_comap.mpr hstable) ?_
  intro heq
  obtain ⟨n, hn⟩ := hnil
  have hpow : ∀ m : ℕ, ∀ x ∈ U, ∃ y ∈ U, (B ^ m) y = x := by
    intro m
    induction m with
    | zero =>
        intro x hx
        exact ⟨x, hx, by simp⟩
    | succ m ih =>
        intro x hx
        have hx' : x ∈ U.map B := by rwa [heq]
        obtain ⟨y, hy, rfl⟩ := hx'
        obtain ⟨z, hz, rfl⟩ := ih y hy
        exact ⟨z, hz, by rw [pow_succ', Module.End.mul_apply]⟩
  apply hU
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y, _, rfl⟩ := hpow n x hx
  simp [hn]

private lemma commute_prod (A : ι → End k T)
    (hcomm : ∀ i j, Commute (A i) (A j)) (i : ι) (l : List ι) :
    Commute (A i) (l.map A).prod := by
  induction l with
  | nil =>
      simp [Commute, SemiconjBy]
  | cons j l ih =>
      rw [List.map_cons, List.prod_cons]
      exact (hcomm i j).mul_right ih

/-- A product of dim U commuting nilpotents preserving U kills U. -/
theorem kill (U : Submodule k T) (A : ι → End k T)
    (hcomm : ∀ i j, Commute (A i) (A j)) (hnil : ∀ i, IsNilpotent (A i))
    (hstable : ∀ i, U ≤ U.comap (A i)) (l : List ι) (hlen : finrank k U ≤ l.length) :
    ∀ t ∈ U, (l.map A).prod t = 0 := by
  induction l generalizing U with
  | nil =>
      have hbot : U = ⊥ := by
        by_contra hne
        have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
        simp only [List.length_nil] at hlen
        omega
      intro t ht
      rw [hbot, Submodule.mem_bot] at ht
      rw [ht, map_zero]
  | cons i l ih =>
      intro t ht
      by_cases hbot : U = ⊥
      · rw [hbot, Submodule.mem_bot] at ht
        rw [ht, map_zero]
      have hlt : U.map (A i) < U :=
        map_lt_of_nilpotent U (A i) hbot (hnil i) (hstable i)
      have hstable' : ∀ j, U.map (A i) ≤ (U.map (A i)).comap (A j) := by
        intro j y hy
        obtain ⟨x, hx, rfl⟩ := hy
        change A j (A i x) ∈ U.map (A i)
        refine ⟨A j x, hstable j hx, ?_⟩
        change (A i * A j) x = (A j * A i) x
        rw [(hcomm i j).eq]
      have hlen' : finrank k (U.map (A i)) ≤ l.length := by
        have hdim := Submodule.finrank_lt_finrank_of_lt hlt
        rw [List.length_cons] at hlen
        omega
      rw [List.map_cons, List.prod_cons, (commute_prod A hcomm i l).eq,
        Module.End.mul_apply]
      exact ih (U.map (A i)) hstable' hlen' (A i t) ⟨t, ht, rfl⟩

private lemma primary_of_intertwining {V : Type*} [AddCommGroup V] [Module k V]
    (P : End k T) (Q : End k V) (B : V →ₗ[k] T) (W : Submodule k V)
    (hQ : W ≤ W.comap Q) (hB : ∀ x ∈ W, P (B x) = B (Q x))
    (a : k) (x : V) (hx : x ∈ W) (he : x ∈ Q.maxGenEigenspace a) :
    B x ∈ P.maxGenEigenspace a := by
  have hpow (n : ℕ) :
      ∀ y ∈ W, ((P - a • 1) ^ n) (B y) = B (((Q - a • 1) ^ n) y) := by
    induction n with
    | zero =>
        intro y hy
        simp
    | succ n ih =>
        intro y hy
        have hy' : (Q - a • 1) y ∈ W := by
          change Q y - a • y ∈ W
          exact W.sub_mem (hQ hy) (W.smul_mem a hy)
        have hstep : (P - a • 1) (B y) = B ((Q - a • 1) y) := by
          change P (B y) - a • B y = B (Q y - a • y)
          rw [hB y hy, map_sub, map_smul]
        calc
          ((P - a • 1) ^ (n + 1)) (B y) =
              ((P - a • 1) ^ n) ((P - a • 1) (B y)) := by
                rw [pow_succ, Module.End.mul_apply]
          _ = B (((Q - a • 1) ^ n) ((Q - a • 1) y)) := by
                rw [hstep, ih _ hy']
          _ = B (((Q - a • 1) ^ (n + 1)) y) := by
                rw [pow_succ, Module.End.mul_apply]
  rw [Module.End.mem_maxGenEigenspace] at he ⊢
  obtain ⟨n, hn⟩ := he
  refine ⟨n, ?_⟩
  rw [hpow n x hx, hn, map_zero]

/-- Spectral splitting improves the bound to the largest primary dimension. -/
theorem spectral [IsAlgClosed k] (U : Submodule k T) (A : ι → End k T)
    (hcomm : ∀ i j, Commute (A i) (A j)) (hnil : ∀ i, IsNilpotent (A i))
    (hstable : ∀ i, U ≤ U.comap (A i)) (P : End k T)
    (hp : U ≤ U.comap P) (hc : ∀ i, ∀ t ∈ U, P (A i t) = A i (P t))
    (l : List ι) (hlen : ∀ a, finrank k (P.maxGenEigenspace a) ≤ l.length) :
    ∀ t ∈ U, (l.map A).prod t = 0 := by
  let Q : End k U := P.restrict (by intro x hx; exact hp hx)
  have hker : (⨆ a : k, Q.maxGenEigenspace a) ≤
      (LinearMap.ker (l.map A).prod).comap U.subtype := by
    refine iSup_le fun a => ?_
    let W : Submodule k T := U ⊓ P.maxGenEigenspace a
    have hw : ∀ i, W ≤ W.comap (A i) := by
      intro i y hy
      change A i y ∈ U ⊓ P.maxGenEigenspace a
      exact ⟨hstable i hy.1,
        primary_of_intertwining P P (A i) U hp (hc i) a y hy.1 hy.2⟩
    have hdim : finrank k W ≤ l.length :=
      (Submodule.finrank_mono
        (show W ≤ P.maxGenEigenspace a from inf_le_right)).trans (hlen a)
    intro u hu
    have he : U.subtype u ∈ P.maxGenEigenspace a :=
      primary_of_intertwining P Q U.subtype ⊤
        (by simp) (by intro x _; rfl) a u (by simp) hu
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    exact kill W A hcomm hnil hw l hdim (U.subtype u) ⟨u.property, he⟩
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at hker
  intro t ht
  let u : U := ⟨t, ht⟩
  have hu : u ∈ (⊤ : Submodule k U) := by simp
  have hz := hker hu
  rw [Submodule.mem_comap, LinearMap.mem_ker] at hz
  exact hz

end RankCriteria.ChainKill

end
