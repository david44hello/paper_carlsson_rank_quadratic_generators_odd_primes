-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Quiver

@[expose] public section
noncomputable section

namespace RankCriteria.NoSplit

open Module

open RankCriteria.Quiver
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

private theorem exists_projection (L M : Submodule k T) (h : IsCompl L M) :
    ∃ P : End k T, (∀ x : T, P x ∈ L ∧ x - P x ∈ M) ∧
      ∀ x y : T, y ∈ L → x - y ∈ M → P x = y := by
  have decomp : ∀ x : T, ∃ y : T, y ∈ L ∧ x - y ∈ M := by
    intro x
    have hx : x ∈ L ⊔ M := by
      rw [h.sup_eq_top]
      simp
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hx
    refine ⟨y, hy, ?_⟩
    rw [← he, add_sub_cancel_left]
    exact hz
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice decomp
  have uniq (x y : T) (hy : y ∈ L) (hxy : x - y ∈ M) : f x = y := by
    have hd : f x - y ∈ L ⊓ M := by
      refine ⟨L.sub_mem (hf x).1 hy, ?_⟩
      rw [show f x - y = (x - y) - (x - f x) by abel]
      exact M.sub_mem hxy (hf x).2
    rw [h.inf_eq_bot] at hd
    change f x - y = 0 at hd
    exact sub_eq_zero.mp hd
  let P : End k T :=
    { toFun := f
      map_add' := by
        intro x y
        apply uniq
        · exact L.add_mem (hf x).1 (hf y).1
        · rw [show x + y - (f x + f y) = (x - f x) + (y - f y) by abel]
          exact M.add_mem (hf x).2 (hf y).2
      map_smul' := by
        intro c x
        change f (c • x) = c • f x
        apply uniq
        · exact L.smul_mem c (hf x).1
        · rw [← smul_sub]
          exact M.smul_mem c (hf x).2 }
  exact ⟨P, hf, uniq⟩

/-- Idempotents in the joint centralizer characterize common invariant splittings. -/
theorem iff (X Y : End k T) :
    NoSplit X Y ↔ ∀ L M : Submodule k T, IsCompl L M →
      L ≤ L.comap X → L ≤ L.comap Y → M ≤ M.comap X → M ≤ M.comap Y → L = ⊥ ∨ M = ⊥ := by
  constructor
  · intro hs L M h hLX hLY hMX hMY
    obtain ⟨P, hp, uniq⟩ := exists_projection L M h
    have fixL (x : T) (hx : x ∈ L) : P x = x := by
      apply uniq x x hx
      rw [sub_self]
      exact M.zero_mem
    have comm (A : End k T) (hL : L ≤ L.comap A) (hM : M ≤ M.comap A) :
        Commute P A := by
      show P * A = A * P
      apply LinearMap.ext
      intro x
      change P (A x) = A (P x)
      apply uniq
      · exact hL (hp x).1
      · rw [← map_sub]
        exact hM (hp x).2
    have hid : P * P = P := by
      apply LinearMap.ext
      intro x
      exact fixL (P x) (hp x).1
    rcases hs P (comm X hLX hMX) (comm Y hLY hMY) hid with hzero | hone
    · left
      refine le_antisymm ?_ bot_le
      intro x hx
      have he := (fixL x hx).symm
      rw [hzero] at he
      change x = 0
      exact he
    · right
      refine le_antisymm ?_ bot_le
      intro x hx
      have he : P x = 0 := uniq x 0 L.zero_mem (by simpa using hx)
      rw [hone] at he
      change x = 0
      exact he
  · intro hs P hX hY hid
    have hp (x : T) : P (P x) = P x :=
      congrArg (fun F : End k T => F x) hid
    have hdiff (x : T) : x - P x ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker, map_sub, hp, sub_self]
    have hc : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
      refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
      · refine le_antisymm ?_ bot_le
        intro x hx
        obtain ⟨hr, hk⟩ := hx
        obtain ⟨y, rfl⟩ := hr
        change P y = 0
        exact (hp y).symm.trans (LinearMap.mem_ker.mp hk)
      · refine le_antisymm le_top ?_
        intro x _
        exact Submodule.mem_sup.mpr
          ⟨P x, ⟨x, rfl⟩, x - P x, hdiff x, by abel⟩
    have hcomm (A : End k T) (ha : Commute P A) (x : T) :
        P (A x) = A (P x) :=
      congrArg (fun F : End k T => F x) ha.eq
    have stableRange (A : End k T) (ha : Commute P A) :
        LinearMap.range P ≤ (LinearMap.range P).comap A := by
      rintro _ ⟨x, rfl⟩
      change A (P x) ∈ LinearMap.range P
      exact ⟨A x, hcomm A ha x⟩
    have stableKer (A : End k T) (ha : Commute P A) :
        LinearMap.ker P ≤ (LinearMap.ker P).comap A := by
      intro x hx
      change A x ∈ LinearMap.ker P
      rw [LinearMap.mem_ker, hcomm A ha, LinearMap.mem_ker.mp hx, map_zero]
    rcases hs (LinearMap.range P) (LinearMap.ker P) hc
        (stableRange X hX) (stableRange Y hY)
        (stableKer X hX) (stableKer Y hY) with hr | hk
    · left
      apply LinearMap.ext
      intro x
      have hx : P x ∈ LinearMap.range P := ⟨x, rfl⟩
      rw [hr] at hx
      change P x = 0 at hx
      exact hx
    · right
      apply LinearMap.ext
      intro x
      have hx := hdiff x
      rw [hk] at hx
      change x - P x = 0 at hx
      exact (sub_eq_zero.mp hx).symm

end RankCriteria.NoSplit

end
