-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section

noncomputable section

namespace RankCriteria.Projection

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {r n : ℕ}

private lemma count_as_sum {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ a ∈ s, if P a then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private lemma sum_val_succ (r : ℕ) :
    (∑ b : Fin r, (b.val + 1)) = Nat.choose (r + 1) 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ b : Fin r, (b.val + 1)) + (r + 1) =
      Nat.choose ((r + 1) + 1) (1 + 1)
    rw [ih, Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right]
    exact Nat.add_comm _ _

private lemma card_upper_pairs (r : ℕ) :
    (Finset.univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2).card =
      Nat.choose (r + 1) 2 := by
  rw [count_as_sum, Fintype.sum_prod_type, Finset.sum_comm, ← sum_val_succ r]
  refine Finset.sum_congr rfl ?_
  intro b _
  change (∑ a : Fin r, if a ≤ b then (1 : ℕ) else 0) = b.val + 1
  have hI : (Finset.univ.filter fun a : Fin r => a ≤ b) = Finset.Iic b := by
    ext a
    simp
  rw [← count_as_sum Finset.univ (fun a : Fin r => a ≤ b), hI, Fin.card_Iic]

private lemma card_strict_pairs (s : Finset (Fin r)) :
    ((s ×ˢ s).filter fun p => p.2 < p.1).card = Nat.choose s.card 2 := by
  let t := s ×ˢ s
  have hswap :
      (t.filter fun p => p.1 < p.2).card =
        (t.filter fun p => p.2 < p.1).card := by
    apply Finset.card_bij (fun (p : Fin r × Fin r) _ => p.swap)
    · intro p hp
      simpa [t, and_comm, and_left_comm, and_assoc] using hp
    · intro p _ q _ he
      simpa using congrArg Prod.swap he
    · intro p hp
      refine ⟨p.swap, ?_, ?_⟩
      · simpa [t, and_comm, and_left_comm, and_assoc] using hp
      · simp
  have hdiag : (t.filter fun p => p.1 = p.2).card = s.card := by
    symm
    apply Finset.card_bij (fun (a : Fin r) _ => (a, a))
    · intro a ha
      simp [t, ha]
    · intro a _ b _ he
      exact congrArg Prod.fst he
    · rintro ⟨a, b⟩ hp
      simp only [t, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨a, hp.1.1, Prod.ext rfl hp.2⟩
  have hcount :
      (t.filter fun p => p.1 < p.2).card +
        (t.filter fun p => p.2 < p.1).card +
        (t.filter fun p => p.1 = p.2).card = t.card := by
    calc
      _ = ∑ _p ∈ t, (1 : ℕ) := by
        rw [count_as_sum, count_as_sum, count_as_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro p _
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · simp [h, not_lt.mpr h.le, h.ne]
        · simp [h]
        · simp [h, not_lt.mpr h.le, h.ne']
      _ = t.card := by simp
  have ht : t.card = s.card * s.card := by
    simp [t]
  rw [hswap, hdiag, ht] at hcount
  change (t.filter fun p => p.2 < p.1).card = Nat.choose s.card 2
  simp only [Nat.choose_two_right, Nat.mul_sub, Nat.sub_mul,
    Nat.mul_one, Nat.one_mul]
  omega

private lemma card_lower_fibers (σ : Fin r → Fin n) :
    (Finset.univ.filter fun p : Fin r × Fin r =>
      p.2 < p.1 ∧ σ p.1 = σ p.2).card =
      ∑ i : Fin n, Nat.choose (blockSize σ i) 2 := by
  let t := Finset.univ.filter fun p : Fin r × Fin r =>
    p.2 < p.1 ∧ σ p.1 = σ p.2
  calc
    t.card = ∑ p ∈ t, ∑ i : Fin n, if σ p.1 = i then (1 : ℕ) else 0 := by
      simp
    _ = ∑ i : Fin n, (t.filter fun p => σ p.1 = i).card := by
      rw [Finset.sum_comm]
      simp only [count_as_sum]
    _ = ∑ i : Fin n, Nat.choose (blockSize σ i) 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      let s := Finset.univ.filter fun a => σ a = i
      have hi : (t.filter fun p => σ p.1 = i) =
          ((s ×ˢ s).filter fun p => p.2 < p.1) := by
        ext p
        simp only [t, s, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h, he⟩, ha⟩
          exact ⟨⟨ha, he.symm.trans ha⟩, h⟩
        · rintro ⟨⟨ha, hb⟩, h⟩
          exact ⟨⟨h, ha.trans hb.symm⟩, ha⟩
      rw [hi]
      exact card_strict_pairs s

theorem card_step_pairs (σ : Fin r → Fin n) (hσ : Monotone σ) :
    (Finset.univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2).card =
      Nat.choose (r + 1) 2 ∧
    (Finset.univ.filter fun p : Fin r × Fin r => σ p.1 ≤ σ p.2).card =
      triangularBound σ := by
  refine ⟨card_upper_pairs r, ?_⟩
  have hsplit :
      (Finset.univ.filter fun p : Fin r × Fin r => σ p.1 ≤ σ p.2).card =
        (Finset.univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2).card +
        (Finset.univ.filter fun p : Fin r × Fin r =>
          p.2 < p.1 ∧ σ p.1 = σ p.2).card := by
    rw [count_as_sum, count_as_sum, count_as_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p _
    rcases le_or_gt p.1 p.2 with h | h
    · simp [h, hσ h, not_lt.mpr h]
    · rcases (hσ h.le).lt_or_eq with hs | hs
      · simp [h, not_le.mpr h, not_le.mpr hs, ne_of_gt hs]
      · simp [h, not_le.mpr h, hs]
  unfold triangularBound
  rw [hsplit, card_upper_pairs, card_lower_fibers]

variable (K : Type*) [Field K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Module Submodule in
private lemma finrank_span_restrict {α : Type*} (f : α → V) (s : Finset α)
    (h : ∀ U : Submodule K V, (∀ p ∈ s, f p ∈ U) → ∀ p, f p ∈ U) :
    Module.finrank K (Submodule.span K (Set.range f)) ≤ s.card := by
  let g : ↥s → V := fun p => f p.val
  have he :
      Submodule.span K (Set.range f) = Submodule.span K (Set.range g) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, rfl⟩
      refine h _ ?_ p
      intro q hq
      exact Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨p.val, rfl⟩
  rw [he]
  calc
    Module.finrank K (Submodule.span K (Set.range g)) ≤ Fintype.card ↥s := by
      apply finrank_range_le_card
    _ = s.card := by simp

theorem finrank_commonOutput_le (σ : Fin r → Fin n) (hσ : Monotone σ)
    (x : Fin r → Fin r → V)
    (hzero : ∀ a b, σ b < σ a → x a b = 0) :
    Module.finrank K (commonOutput K x) ≤ triangularBound σ := by
  rw [← (card_step_pairs σ hσ).2]
  unfold commonOutput
  refine finrank_span_restrict K _ _ ?_
  intro U hU p
  change x p.1 p.2 ∈ U
  rcases le_or_gt (σ p.1) (σ p.2) with h | h
  · exact hU p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · rw [hzero _ _ h]
    exact U.zero_mem

theorem finrank_projectedOutput_le (σ : Fin r → Fin n) (hσ : Monotone σ)
    (x : Fin r → Fin r → V) (π : V →ₗ[K] W)
    (hzero : ∀ a b, σ b < σ a → x a b = 0)
    (hsym : ∀ a b, σ a = σ b →
      π (x a b) = π (x b a) ∨ π (x a b) = -π (x b a)) :
    Module.finrank K ((commonOutput K x).map π) ≤ Nat.choose (r + 1) 2 := by
  rw [← (card_step_pairs σ hσ).1]
  unfold commonOutput
  rw [Submodule.map_span, ← Set.range_comp]
  refine finrank_span_restrict K _ _ ?_
  intro U hU p
  change π (x p.1 p.2) ∈ U
  rcases le_or_gt p.1 p.2 with h | h
  · exact hU p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · rcases (hσ h.le).lt_or_eq with hs | hs
    · rw [hzero _ _ hs, map_zero]
      exact U.zero_mem
    · have hm : π (x p.2 p.1) ∈ U :=
        hU (p.2, p.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩)
      rcases hsym p.1 p.2 hs.symm with he | he
      · rw [he]
        exact hm
      · rw [he]
        exact U.neg_mem hm

private lemma card_positive_fin (r : ℕ) :
    Fintype.card {i : Fin r // 0 < i.val} = r - 1 := by
  cases r with
  | zero =>
    exact Fintype.card_eq_zero_iff.mpr ⟨fun i => Fin.elim0 i.val⟩
  | succ r =>
    let e : Fin r ≃ {i : Fin (r + 1) // 0 < i.val} :=
      { toFun := fun i => ⟨i.succ, Nat.succ_pos _⟩
        invFun := fun j => ⟨j.val.val - 1, by
          have hj := j.property
          have hlt := j.val.isLt
          omega⟩
        left_inv := by
          intro i
          apply Fin.ext
          change i.val + 1 - 1 = i.val
          omega
        right_inv := by
          intro j
          apply Subtype.ext
          apply Fin.ext
          change j.val.val - 1 + 1 = j.val.val
          have hj := j.property
          omega }
    rw [← Fintype.card_congr e, Fintype.card_fin]
    omega

private lemma commonOutput_first_zero
    (x : Fin r → Fin r → W × (Fin r → K))
    (hfirst : ∀ a b (i : Fin r), i.val = 0 → (x a b).2 i = 0)
    (z : W × (Fin r → K)) (hz : z ∈ commonOutput K x)
    (i : Fin r) (hi : i.val = 0) :
    z.2 i = 0 := by
  unfold commonOutput at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨p, rfl⟩
    exact hfirst p.1 p.2 i hi
  | zero => rfl
  | add u v _ _ hu hv =>
    change u.2 i + v.2 i = 0
    rw [hu, hv, add_zero]
  | smul c u _ hu =>
    change c • u.2 i = (0 : K)
    rw [hu, smul_zero]

theorem finrank_commonOutput_degree_one_le (σ : Fin r → Fin n) (hσ : Monotone σ)
    (x : Fin r → Fin r → W × (Fin r → K))
    (hzero : ∀ a b, σ b < σ a → x a b = 0)
    (hsym : ∀ a b, σ a = σ b →
      (x a b).1 = (x b a).1 ∨ (x a b).1 = -(x b a).1)
    (hfirst : ∀ a b (i : Fin r), i.val = 0 → (x a b).2 i = 0) :
    Module.finrank K (commonOutput K x) ≤
      min (triangularBound σ) (Nat.choose (r + 1) 2 + (r - 1)) := by
  refine le_min (finrank_commonOutput_le K σ hσ x hzero) ?_
  let S := commonOutput K x
  let π : (W × (Fin r → K)) →ₗ[K] W := LinearMap.fst K W (Fin r → K)
  let f : S →ₗ[K] W := π.comp S.subtype
  haveI : Module.Finite K S := by
    unfold S commonOutput
    apply Module.Finite.span_of_finite
    exact Set.finite_range _
  have hrange : LinearMap.range f = S.map π := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hr : Module.finrank K (LinearMap.range f) ≤ Nat.choose (r + 1) 2 := by
    rw [hrange]
    exact finrank_projectedOutput_le K σ hσ x π hzero hsym
  let I := {i : Fin r // 0 < i.val}
  let g : LinearMap.ker f →ₗ[K] (I → K) :=
    { toFun := fun z i => z.val.val.2 i.val
      map_add' := by
        intro a b
        rfl
      map_smul' := by
        intro c a
        rfl }
  have hg : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have ha : a.val.val.1 = 0 := a.property
      have hb : b.val.val.1 = 0 := b.property
      exact ha.trans hb.symm
    · funext i
      by_cases hi : i.val = 0
      · have ha := commonOutput_first_zero K x hfirst
          a.val.val a.val.property i hi
        have hb := commonOutput_first_zero K x hfirst
          b.val.val b.val.property i hi
        exact ha.trans hb.symm
      · exact congrFun he ⟨i, Nat.pos_of_ne_zero hi⟩
  have hk : Module.finrank K (LinearMap.ker f) ≤ r - 1 := by
    calc
      Module.finrank K (LinearMap.ker f) ≤ Module.finrank K (I → K) :=
        LinearMap.finrank_le_finrank_of_injective hg
      _ = Fintype.card I := by simp
      _ = r - 1 := card_positive_fin r
  change Module.finrank K S ≤ _
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add hr hk

end RankCriteria.Projection

end
