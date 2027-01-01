-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.BlockSplit

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

section

omit [FiniteDimensional k T]

private lemma separating_space (S : Submodule k T) (w : T) (hw : w ∉ S) :
    ∃ N : Submodule k T, S ≤ N ∧ w ∉ N ∧
      ∀ t : T, ∃ c : k, t - c • w ∈ N := by
  obtain ⟨K, hK⟩ := exists_isCompl (S ⊔ Submodule.span k ({w} : Set T))
  refine ⟨S ⊔ K, le_sup_left, ?_, ?_⟩
  · intro h
    obtain ⟨s, hs, z, hz, he⟩ := Submodule.mem_sup.mp h
    have hz' : z ∈ S ⊔ Submodule.span k ({w} : Set T) := by
      refine Submodule.mem_sup.mpr
        ⟨-s, S.neg_mem hs, w, Submodule.subset_span (by simp), ?_⟩
      rw [← he]
      abel
    have hz₀ : z ∈ (S ⊔ Submodule.span k ({w} : Set T)) ⊓ K := ⟨hz', hz⟩
    rw [hK.inf_eq_bot, Submodule.mem_bot] at hz₀
    rw [hz₀, add_zero] at he
    apply hw
    rw [← he]
    exact hs
  · intro t
    have ht : t ∈ (S ⊔ Submodule.span k ({w} : Set T)) ⊔ K := by
      rw [hK.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨s, hs, d, hd, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hd
    exact ⟨c, Submodule.mem_sup.mpr ⟨s, hs, z, hz, by abel⟩⟩

private def chainSpan (Y : End k T) (n : ℕ) (v : T) : Submodule k T :=
  Submodule.span k (Set.range fun j : Fin n => (Y ^ (j : ℕ)) v)

private lemma mem_chainSpan (Y : End k T) (v : T) {j n : ℕ} (hj : j < n) :
    (Y ^ j) v ∈ chainSpan Y n v := by
  unfold chainSpan
  exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

private lemma chainSpan_succ (Y : End k T) (n : ℕ) (v : T) :
    chainSpan Y (n + 1) v =
      Submodule.span k ({v} : Set T) ⊔ chainSpan Y n (Y v) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    change (Y ^ j) v ∈ Submodule.span k ({v} : Set T) ⊔ chainSpan Y n (Y v)
    cases j with
    | zero =>
      rw [pow_zero, Module.End.one_apply]
      exact Submodule.mem_sup.mpr
        ⟨v, Submodule.subset_span (by simp), 0,
          (chainSpan Y n (Y v)).zero_mem, add_zero v⟩
    | succ j =>
      rw [pow_succ, Module.End.mul_apply]
      exact Submodule.mem_sup.mpr
        ⟨0, (Submodule.span k ({v} : Set T)).zero_mem, (Y ^ j) (Y v),
          mem_chainSpan Y (Y v) (Nat.lt_of_succ_lt_succ hj), zero_add _⟩
  · refine sup_le ?_ ?_
    · refine Submodule.span_le.mpr ?_
      intro x hx
      have he : x = v := hx
      subst x
      change v ∈ chainSpan Y (n + 1) v
      have hv := mem_chainSpan Y v (Nat.zero_lt_succ n)
      rw [pow_zero, Module.End.one_apply] at hv
      exact hv
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      change (Y ^ j) (Y v) ∈ chainSpan Y (n + 1) v
      rw [← Module.End.mul_apply, ← pow_succ]
      exact mem_chainSpan Y v (Nat.succ_lt_succ hj)

private lemma commute_pow_apply {X Y : End k T} (hc : Commute X Y)
    (j : ℕ) (t : T) :
    X ((Y ^ j) t) = (Y ^ j) (X t) := by
  change (X * Y ^ j) t = (Y ^ j * X) t
  rw [(hc.pow_right j).eq]

private lemma chainSpan_le_ker {X Y : End k T} (hc : Commute X Y)
    (n : ℕ) {v : T} (hx : X v = 0) :
    chainSpan Y n v ≤ LinearMap.ker X := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  change (Y ^ (j : ℕ)) v ∈ LinearMap.ker X
  rw [LinearMap.mem_ker, commute_pow_apply hc, hx, map_zero]

private lemma chainSpan_stable (Y : End k T) (n : ℕ) (v : T)
    (hy : (Y ^ n) v = 0) :
    chainSpan Y n v ≤ (chainSpan Y n v).comap Y := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  change Y ((Y ^ j) v) ∈ chainSpan Y n v
  rw [← Module.End.mul_apply, ← pow_succ']
  by_cases h : j + 1 < n
  · exact mem_chainSpan Y v h
  · have he : j + 1 = n := by omega
    rw [he, hy]
    exact (chainSpan Y n v).zero_mem

private lemma chainSpan_tests (Y : End k T) (N : Submodule k T)
    (n : ℕ) (v : T) (hy : (Y ^ n) v = 0)
    (h : ∀ j : ℕ, n = j + 1 →
      (Y ^ j) v ∉ N ∧ ∀ t : T, ∃ c : k, t - c • (Y ^ j) v ∈ N) :
    (∀ t : T, ∃ l ∈ chainSpan Y n v,
      ∀ j : ℕ, j < n → (Y ^ j) (t - l) ∈ N) ∧
    (∀ l ∈ chainSpan Y n v,
      (∀ j : ℕ, j < n → (Y ^ j) l ∈ N) → l = 0) := by
  induction n generalizing v with
  | zero =>
    constructor
    · intro t
      refine ⟨0, (chainSpan Y 0 v).zero_mem, ?_⟩
      intro j hj
      omega
    · intro l hl _
      have hbot : chainSpan Y 0 v ≤ (⊥ : Submodule k T) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact Fin.elim0 j
      have hl' : l ∈ (⊥ : Submodule k T) := hbot hl
      rw [Submodule.mem_bot] at hl'
      exact hl'
  | succ n ih =>
    obtain ⟨hw, hs⟩ := h n rfl
    have hy' : (Y ^ n) (Y v) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hy
    have h' : ∀ j : ℕ, n = j + 1 →
        (Y ^ j) (Y v) ∉ N ∧
          ∀ t : T, ∃ c : k, t - c • (Y ^ j) (Y v) ∈ N := by
      intro j hj
      rw [← Module.End.mul_apply, ← pow_succ]
      exact h (j + 1) (by omega)
    obtain ⟨hex, hu⟩ := ih (Y v) hy' h'
    have hk : chainSpan Y n (Y v) ≤ LinearMap.ker (Y ^ n) :=
      chainSpan_le_ker ((Commute.refl Y).pow_left n) n hy'
    rw [chainSpan_succ]
    constructor
    · intro t
      obtain ⟨c, hc⟩ := hs ((Y ^ n) t)
      obtain ⟨l, hl, ht⟩ := hex (t - c • v)
      refine ⟨c • v + l, Submodule.mem_sup.mpr
        ⟨c • v, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, l, hl, rfl⟩, ?_⟩
      intro j hj
      rw [show t - (c • v + l) = t - c • v - l by abel]
      by_cases he : j = n
      · subst j
        have hzl : (Y ^ n) l = 0 := LinearMap.mem_ker.mp (hk hl)
        rw [map_sub, map_sub, map_smul, hzl, sub_zero]
        exact hc
      · exact ht j (by omega)
    · intro l hl ht
      obtain ⟨u, hu', z, hz, rfl⟩ := Submodule.mem_sup.mp hl
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu'
      have hz₀ : (Y ^ n) z = 0 := LinearMap.mem_ker.mp (hk hz)
      have hc := ht n (Nat.lt_succ_self n)
      rw [map_add, map_smul, hz₀, add_zero] at hc
      have hc₀ : c = 0 := by
        by_contra hne
        apply hw
        simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
          N.smul_mem c⁻¹ hc
      rw [hc₀, zero_smul, zero_add] at ht ⊢
      exact hu z hz (fun j hj => ht j (by omega))

private def orbitKer (Y : End k T) (N : Submodule k T) : Submodule k T where
  carrier := {t | ∀ j : ℕ, (Y ^ j) t ∈ N}
  zero_mem' := by
    intro j
    rw [map_zero]
    exact N.zero_mem
  add_mem' := by
    intro x y hx hy j
    rw [map_add]
    exact N.add_mem (hx j) (hy j)
  smul_mem' := by
    intro c x hx j
    rw [map_smul]
    exact N.smul_mem c (hx j)

private lemma orbitKer_stable (Y : End k T) (N : Submodule k T) :
    orbitKer Y N ≤ (orbitKer Y N).comap Y := by
  intro t ht
  change ∀ j : ℕ, (Y ^ j) t ∈ N at ht
  change ∀ j : ℕ, (Y ^ j) (Y t) ∈ N
  intro j
  rw [← Module.End.mul_apply, ← pow_succ]
  exact ht (j + 1)

private lemma range_le_orbitKer {X Y : End k T} (hc : Commute X Y)
    (N : Submodule k T) (hX : LinearMap.range X ≤ N) :
    LinearMap.range X ≤ orbitKer Y N := by
  rintro _ ⟨t, rfl⟩
  change ∀ j : ℕ, (Y ^ j) (X t) ∈ N
  intro j
  apply hX
  exact ⟨(Y ^ j) t, commute_pow_apply hc j t⟩

private lemma chainSpan_isCompl (Y : End k T) (N : Submodule k T)
    (i : ℕ) (v : T) (hy : (Y ^ (i + 1)) v = 0)
    (hY : LinearMap.range (Y ^ (i + 1)) ≤ N)
    (hw : (Y ^ i) v ∉ N)
    (hs : ∀ t : T, ∃ c : k, t - c • (Y ^ i) v ∈ N) :
    IsCompl (chainSpan Y (i + 1) v) (orbitKer Y N) := by
  obtain ⟨hex, hu⟩ := chainSpan_tests Y N (i + 1) v hy (by
    intro j hj
    have he : j = i := by omega
    subst j
    exact ⟨hw, hs⟩)
  constructor
  · apply disjoint_iff.mpr
    refine le_antisymm ?_ bot_le
    intro t ht
    have hm : ∀ j : ℕ, (Y ^ j) t ∈ N := ht.2
    change t ∈ (⊥ : Submodule k T)
    rw [Submodule.mem_bot]
    exact hu t ht.1 (fun j _ => hm j)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro t _
    obtain ⟨l, hl, ht⟩ := hex t
    refine Submodule.mem_sup.mpr ⟨l, hl, t - l, ?_, by abel⟩
    change ∀ j : ℕ, (Y ^ j) (t - l) ∈ N
    intro j
    by_cases hj : j < i + 1
    · exact ht j hj
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hj)
      rw [hm, pow_add, Module.End.mul_apply]
      exact hY ⟨(Y ^ m) (t - l), rfl⟩

end

theorem split_span (X Y : End k T) (hc : Commute X Y)
    (i : ℕ) (v : T) (hx : X v = 0) (hy : (Y ^ (i + 1)) v = 0)
    (hv : (Y ^ i) v ∉ LinearMap.range X ⊔ LinearMap.range (Y ^ (i + 1))) :
    ∃ L M : Submodule k T, IsCompl L M ∧
      L = Submodule.span k (Set.range fun j : Fin (i+1) => (Y ^ (j : ℕ)) v) ∧ Single Y L ∧ L ≤ LinearMap.ker X ∧
      LinearMap.range X ≤ M ∧ L ≤ L.comap Y ∧ M ≤ M.comap Y := by
  obtain ⟨N, hN, hw, hs⟩ := separating_space
    (LinearMap.range X ⊔ LinearMap.range (Y ^ (i + 1))) ((Y ^ i) v) hv
  have hX : LinearMap.range X ≤ N := le_trans le_sup_left hN
  have hY : LinearMap.range (Y ^ (i + 1)) ≤ N := le_trans le_sup_right hN
  have hv₀ : (Y ^ i) v ≠ 0 := by
    intro he
    apply hw
    rw [he]
    exact N.zero_mem
  refine ⟨chainSpan Y (i + 1) v, orbitKer Y N, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact chainSpan_isCompl Y N i v hy hY hw hs
  · exact ⟨i, v, hv₀, hy, rfl⟩
  · exact chainSpan_le_ker hc (i + 1) hx
  · exact range_le_orbitKer hc N hX
  · exact chainSpan_stable Y (i + 1) v hy
  · exact orbitKer_stable Y N

theorem split (X Y : End k T) (hc : Commute X Y)
    (i : ℕ) (v : T) (hx : X v = 0) (hy : (Y ^ (i + 1)) v = 0)
    (hv : (Y ^ i) v ∉ LinearMap.range X ⊔ LinearMap.range (Y ^ (i + 1))) :
    ∃ L M : Submodule k T, IsCompl L M ∧ Single Y L ∧ L ≤ LinearMap.ker X ∧
      LinearMap.range X ≤ M ∧ L ≤ L.comap Y ∧ M ≤ M.comap Y := by
  obtain ⟨L,M,h,_,hs,hx',hr,hl,hm⟩ := split_span X Y hc i v hx hy hv
  exact ⟨L,M,h,hs,hx',hr,hl,hm⟩

end RankCriteria.BlockSplit

end
