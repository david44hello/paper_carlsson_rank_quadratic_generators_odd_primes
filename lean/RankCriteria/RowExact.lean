-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.GradedDescent
public import RankCriteria.KoszulSquare
public import RankCriteria.RowHomotopy

@[expose] public section
noncomputable section

namespace RankCriteria.RowExact

open Module

open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]
open RowHomotopy GradedDescent

private theorem face (p : ℕ) (L : ι → End k V) (i j : ι) (hji : j ≠ i)
    (H : ℕ → End k V) (hc : ∀ n, Commute (H n) (L j))
    (F : (ι → ℕ) → V) (hz : delta p L F = 0)
    (hF : ∀ α, 0 < α j → F α = 0) (α : ι → ℕ) (ha : 0 < α j) :
    delta p L (retract i H F) α = 0 := by
  have hother (G : (ι → ℕ) → V) (hG : ∀ α, 0 < α j → G α = 0)
      (β : ι → ℕ) (hb : 0 < β j) :
      delta p L G β = KoszulRows.sign k β j • (L j ^ jump p (β j)) (G (down β j)) := by
    change (∑ l, term p L l G β) = _
    rw [Finset.sum_eq_single j]
    · simp [term,hb]
    · intro l _ hl
      have h : 0 < down β l j := by simp [down,Ne.symm hl,hb]
      simp [term,hG _ h]
    · simp
  have hG (β : ι → ℕ) (hb : 0 < β j) : retract i H F β = 0 := by
    have h : 0 < up β i j := by simp [up,hji,hb]
    simp [retract,hF _ h]
  have hdown : down (up α i) j = up (down α j) i := by
    funext l
    by_cases h : l = j
    · subst l
      simp [up,down,hji]
    · simp [up,down,h]
  have h : up α i j = α j := by simp [up,hji]
  have hj := hother F hF (up α i) (h ▸ ha)
  rw [hz,Pi.zero_apply,h,hdown] at hj
  have hs : KoszulRows.sign k (up α i) j ≠ 0 := by
    unfold KoszulRows.sign
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hv := (smul_eq_zero.mp hj.symm).resolve_left hs
  rw [hother _ hG α ha]
  unfold retract
  have hc' (n : ℕ) (v : V) :
      (L j ^ jump p (α j)) (H n v) = H n ((L j ^ jump p (α j)) v) :=
    LinearMap.congr_fun ((hc n).pow_right _).eq.symm v
  rw [map_smul,hc',hv,map_zero,smul_zero,smul_zero]

private theorem degrees (p : ℕ) (L : ι → End k V) (m : ℕ)
    (B : (ι → ℕ) → V) (hb : homogeneous m B) : homogeneous (m+1) (delta p L B) := by
  intro α hα
  change (∑ i, term p L i B α) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : 0 < α i
  · have he := KoszulSigns.decrease α i h
    simp [term,h,hb (down α i) (by omega)]
  · simp [term,h]

theorem exactness (p : ℕ) (L : ι → End k V) (hp : 2 ≤ p)
    (hc : ∀ i j, Commute (L i) (L j)) (hn : ∀ i, (L i)^p = 0)
    (hh : ∀ i, ∃ H : ℕ → End k V,
      (∀ n : ℕ, 0 < n → L i ^ jump p n * H (n-1) + H n * L i ^ jump p (n+1) = 1) ∧
      ∀ j, j ≠ i → ∀ n, Commute (H n) (L j)) : exactRows p L := by
  intro m F hF hz
  suffices step : ∀ (s : Finset ι) (Y : (ι → ℕ) → V), homogeneous (m+1) Y → delta p L Y = 0 →
      (∀ j ∉ s, ∀ α, 0 < α j → Y α = 0) → ∃ B, homogeneous m B ∧ delta p L B = Y by
    exact step Finset.univ F hF hz (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Y hd _ he
    refine ⟨0, fun _ _ => rfl, ?_⟩
    rw [map_zero]
    funext α
    by_cases h : ∃ j, 0 < α j
    · obtain ⟨j,hj⟩ := h
      exact (he j (by simp) α hj).symm
    · push Not at h
      have hzero (j) : α j = 0 := Nat.eq_zero_of_le_zero (h j)
      exact (hd α (by simp [hzero])).symm
  | @insert i s hi ih =>
    intro Y hd hcl he
    obtain ⟨H,hH,hcH⟩ := hh i
    let B := retract i H Y
    have hb : homogeneous m B := by
      intro α ha
      have hu : down (up α i) i = α := by
        funext j
        by_cases h : j = i <;> simp [down,up,h]
      have hw := KoszulSigns.decrease (up α i) i (by simp [up])
      rw [hu] at hw
      simp [B,retract,hd (up α i) (by omega)]
    have hnew : homogeneous (m+1) (Y - delta p L B) := by
      intro α ha
      rw [Pi.sub_apply,hd α ha,degrees p L m B hb α ha,sub_zero]
    have hclosed : delta p L (Y - delta p L B) = 0 := by
      rw [map_sub,hcl,KoszulSquare.square p L hp hc hn B,sub_zero]
    have hsmall (j) (hj : j ∉ s) (α) (ha : 0 < α j) : (Y - delta p L B) α = 0 := by
      by_cases hji : j = i
      · subst j
        have h := cancel p L i H hH hcH Y α ha
        rw [hcl,show retract i H 0 α = 0 by simp [retract],add_zero] at h
        exact sub_eq_zero.mpr h.symm
      · have hj' := he j (by simp [hji,hj])
        rw [Pi.sub_apply,hj' α ha,face p L i j hji H (hcH j hji) Y hcl hj' α ha,sub_zero]
    obtain ⟨C,hC,hEq⟩ := ih _ hnew hclosed hsmall
    refine ⟨C+B,?_,?_⟩
    · intro α ha
      rw [Pi.add_apply,hC _ ha,hb _ ha,add_zero]
    · rw [map_add,hEq,sub_add_cancel]

end RankCriteria.RowExact

end
