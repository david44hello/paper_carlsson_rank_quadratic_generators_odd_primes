-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section

noncomputable section

namespace RankCriteria.PairCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {α : Type*} [DecidableEq α]

private lemma weight_mono (w : α → ℕ) {A B : Finset α} (h : A ⊆ B) :
    weight w A ≤ weight w B := by
  unfold weight
  exact Finset.sum_le_sum_of_subset h

private lemma weight_union_le (w : α → ℕ) (A B : Finset α) :
    weight w (A ∪ B) ≤ weight w A + weight w B := by
  have he : weight w ((A ∪ B) \ B) + weight w B = weight w (A ∪ B) := by
    unfold weight
    exact Finset.sum_sdiff (show B ⊆ A ∪ B from Finset.subset_union_right)
  rw [← he]
  apply Nat.add_le_add_right
  apply weight_mono
  intro x hx
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
  exact (Finset.mem_union.mp hx).resolve_right hn

private lemma weight_split (w : α → ℕ) (A B : Finset α) :
    weight w A ≤ weight w (A \ B) + weight w B := by
  apply le_trans _ (weight_union_le w (A \ B) B)
  apply weight_mono
  intro x hx
  by_cases h : x ∈ B
  · exact Finset.mem_union.mpr (.inr h)
  · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hx, h⟩))

private lemma weight_diff_le (w : α → ℕ) (A B : Finset α) :
    weight w (A \ B) ≤ weight w A :=
  weight_mono w Finset.sdiff_subset

private lemma weight_biUnion_le (w : α → ℕ) (I : Finset ℕ)
    (T : ℕ → Finset α) :
    weight w (I.biUnion T) ≤ ∑ i ∈ I, weight w (T i) := by
  induction I using Finset.induction_on with
  | empty => simp [weight]
  | @insert i I hi ih =>
    have he : (insert i I).biUnion T = T i ∪ I.biUnion T := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨j, hj, hx⟩
        rcases hj with rfl | hj
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj, hx⟩
      · rintro (hx | ⟨j, hj, hx⟩)
        · exact ⟨i, Or.inl rfl, hx⟩
        · exact ⟨j, Or.inr hj, hx⟩
    rw [he, Finset.sum_insert hi]
    exact (weight_union_le w _ _).trans (Nat.add_le_add_left ih _)

theorem marked_gaps (E : Finset (Finset α)) (w : α → ℕ) (B : Finset α)
    (L D : ℕ) (hB : B ∈ E) (hsmall : weight w B ≤ L)
    (hgap : Gaps (E.image (weight w)) D) :
    Gaps (E.image (fun A => weight w (A \ B))) (L + D) := by
  intro b hb hprev
  obtain ⟨a, _, hab⟩ := hprev
  obtain ⟨A, hA, hAb⟩ := Finset.mem_image.mp hb
  let T := E.filter fun C => b ≤ weight w (C \ B)
  have hAT : A ∈ T := Finset.mem_filter.mpr ⟨hA, le_of_eq hAb.symm⟩
  obtain ⟨C, hCT, hmin⟩ :=
    Finset.exists_min_image T (weight w) ⟨A, hAT⟩
  obtain ⟨hC, hCb⟩ := Finset.mem_filter.mp hCT
  have hbc : b ≤ weight w C := hCb.trans (weight_diff_le w C B)
  by_cases h : weight w C ≤ weight w B
  · refine ⟨0, ?_, by omega, by omega⟩
    exact Finset.mem_image.mpr ⟨B, hB, by simp [weight]⟩
  · have hlt : weight w B < weight w C := by omega
    obtain ⟨p, hp, hpc, hcp⟩ :=
      hgap (weight w C) (Finset.mem_image_of_mem _ hC)
        ⟨weight w B, Finset.mem_image_of_mem _ hB, hlt⟩
    obtain ⟨P, hP, hPp⟩ := Finset.mem_image.mp hp
    have hpb : weight w (P \ B) < b := by
      by_contra! hn
      have hm := hmin P (Finset.mem_filter.mpr ⟨hP, hn⟩)
      omega
    have hs := weight_split w P B
    exact ⟨weight w (P \ B), Finset.mem_image_of_mem _ hP, hpb, by omega⟩

private def groups (R : Finset ℕ) (S : ℕ → Finset α) : Finset ℕ :=
  (R.erase 0).filter fun r => fresh R S r ≠ ∅

private def extras (R : Finset ℕ) (S : ℕ → Finset α) : Finset ℕ :=
  R.erase 0 \ groups R S

private def owner (R : Finset ℕ) (S : ℕ → Finset α) (A : Finset α) : ℕ :=
  (R.filter fun q => A ∩ fresh R S q ≠ ∅).sup id

private lemma fresh_subset (R : Finset ℕ) (S : ℕ → Finset α) (r : ℕ) :
    fresh R S r ⊆ S r :=
  Finset.sdiff_subset

private lemma fresh_le {R : Finset ℕ} {S : ℕ → Finset α}
    {i j : ℕ} {x : α} (hi : i ∈ R) (hx : x ∈ S i)
    (hf : x ∈ fresh R S j) : j ≤ i := by
  by_contra! h
  exact (Finset.mem_sdiff.mp hf).2
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩, hx⟩)

private lemma fresh_out {R : Finset ℕ} {S : ℕ → Finset α}
    (hzero : 0 ∈ R) {j : ℕ} (hj : j ≠ 0) {x : α}
    (hx : x ∈ fresh R S j) : x ∉ S 0 := by
  intro h
  have := fresh_le hzero h hx
  omega

private lemma owner_ge {R : Finset ℕ} {S : ℕ → Finset α}
    {A : Finset α} {q : ℕ} {x : α} (hq : q ∈ R)
    (hx : x ∈ A) (hf : x ∈ fresh R S q) :
    q ≤ owner R S A := by
  have h : q ∈ R.filter fun i => A ∩ fresh R S i ≠ ∅ :=
    Finset.mem_filter.mpr ⟨hq, Finset.Nonempty.ne_empty
      ⟨x, Finset.mem_inter.mpr ⟨hx, hf⟩⟩⟩
  exact Finset.le_sup (f := id) h

private lemma owner_mono (R : Finset ℕ) (S : ℕ → Finset α)
    {A B : Finset α} (h : A ⊆ B) :
    owner R S A ≤ owner R S B := by
  unfold owner
  apply Finset.sup_le
  intro q hq
  obtain ⟨hq, hn⟩ := Finset.mem_filter.mp hq
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨ha, hf⟩ := Finset.mem_inter.mp hx
  exact owner_ge hq (h ha) hf

private lemma last_le {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} (hr : r ∈ R) : lastGroup R S r ≤ r := by
  unfold lastGroup
  apply Finset.sup_le
  intro q hq
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hq).2
  obtain ⟨ha, hf⟩ := Finset.mem_inter.mp hx
  exact fresh_le hr ha hf

private lemma last_birth {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} (hr : r ∈ R) (hf : fresh R S r ≠ ∅) :
    lastGroup R S r = r := by
  apply le_antisymm (last_le hr)
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hf
  exact owner_ge hr (fresh_subset R S r hx) hx

private lemma group_data {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} (hr : r ∈ groups R S) :
    r ∈ R ∧ r ≠ 0 ∧ fresh R S r ≠ ∅ := by
  obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hr
  obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hp
  exact ⟨hm, hn, hf⟩

private lemma origin {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} {x : α} (hr : r ∈ R) (hx : x ∈ S r) :
    ∃ q ∈ R, x ∈ fresh R S q := by
  let T := R.filter fun i => x ∈ S i
  have hn : T.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, hx⟩⟩
  let q := T.min' hn
  have hq : q ∈ T := T.min'_mem hn
  obtain ⟨hqR, hxq⟩ := Finset.mem_filter.mp hq
  refine ⟨q, hqR, Finset.mem_sdiff.mpr ⟨hxq, ?_⟩⟩
  intro h
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hiR, hil⟩ := Finset.mem_filter.mp hi
  have hqi : q ≤ i := T.min'_le i (Finset.mem_filter.mpr ⟨hiR, hxi⟩)
  omega

private lemma marked_origin {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} {x : α} (hr : r ∈ R) (hx : x ∈ S r \ S 0) :
    ∃ q ∈ groups R S, q ≤ lastGroup R S r ∧ x ∈ fresh R S q := by
  obtain ⟨hxr, hx0⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨q, hq, hf⟩ := origin hr hxr
  have hn : q ≠ 0 := by
    intro he
    subst q
    exact hx0 (fresh_subset R S 0 hf)
  have hg : q ∈ groups R S :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn, hq⟩,
      Finset.Nonempty.ne_empty ⟨x, hf⟩⟩
  exact ⟨q, hg, owner_ge hq hxr hf, hf⟩

private lemma last_hit {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} (hr : r ∈ R) (hm : (S r \ S 0).Nonempty) :
    lastGroup R S r ∈ groups R S ∧
      (S r ∩ fresh R S (lastGroup R S r)).Nonempty := by
  obtain ⟨x, hx⟩ := hm
  obtain ⟨q, hq, hle, hf⟩ := marked_origin hr hx
  obtain ⟨hqR, hq0, _⟩ := group_data hq
  let T := R.filter fun i => S r ∩ fresh R S i ≠ ∅
  have hn : T.Nonempty := by
    refine ⟨q, Finset.mem_filter.mpr ⟨hqR, ?_⟩⟩
    exact Finset.Nonempty.ne_empty
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hf⟩⟩
  have he : lastGroup R S r = T.max' hn := by
    change T.sup id = _
    apply le_antisymm
    · exact Finset.sup_le fun i hi => T.le_max' i hi
    · exact Finset.le_sup (f := id) (T.max'_mem hn)
  have ht : lastGroup R S r ∈ T := he.symm ▸ T.max'_mem hn
  obtain ⟨hlR, hne⟩ := Finset.mem_filter.mp ht
  have hne' := Finset.nonempty_iff_ne_empty.mpr hne
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hlR⟩, ?_⟩, hne'⟩
  obtain ⟨y, hy⟩ := hne'
  exact Finset.Nonempty.ne_empty ⟨y, (Finset.mem_inter.mp hy).2⟩

private def prior (R : Finset ℕ) (S : ℕ → Finset α) (r : ℕ) : Finset ℕ :=
  R.filter fun i => i < r ∧ lastGroup R S i = lastGroup R S r

private def cell (R : Finset ℕ) (S : ℕ → Finset α) (r : ℕ) :
    Finset (Finset α) :=
  (S r).powerset.filter fun A =>
    owner R S A = lastGroup R S r ∧
      ∀ i ∈ prior R S r, ¬ A ⊆ S i

private lemma rank_eq {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} (hr : r ∈ R) :
    groupRank R S r = (prior R S r).card + 1 := by
  have he :
      (R.filter fun q => q ≤ r ∧ lastGroup R S q = lastGroup R S r) =
        insert r (prior R S r) := by
    ext q
    simp only [prior, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqr, hl⟩
      rcases hqr.eq_or_lt with he | hlt
      · exact Or.inl he
      · exact Or.inr ⟨hq, hlt, hl⟩
    · rintro (rfl | ⟨hq, hqr, hl⟩)
      · exact ⟨hr, le_rfl, rfl⟩
      · exact ⟨hq, hqr.le, hl⟩
  have hn : r ∉ prior R S r := by simp [prior]
  unfold groupRank
  rw [he, Finset.card_insert_of_notMem hn]

private lemma cell_disjoint (R : Finset ℕ) (S : ℕ → Finset α) :
    Set.PairwiseDisjoint (↑R : Set ℕ) (cell R S) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro A hai haj
  obtain ⟨hsi, hoi, hpi⟩ := Finset.mem_filter.mp hai
  obtain ⟨hsj, hoj, hpj⟩ := Finset.mem_filter.mp haj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hpj i (Finset.mem_filter.mpr ⟨hi, h, hoi.symm.trans hoj⟩)
      (Finset.mem_powerset.mp hsi)
  · exact hpi j (Finset.mem_filter.mpr ⟨hj, h, hoj.symm.trans hoi⟩)
      (Finset.mem_powerset.mp hsj)

private lemma zero_cell {R : Finset ℕ} {S : ℕ → Finset α}
    (hzero : 0 ∈ R) :
    cell R S 0 = (S 0).powerset := by
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro A hA
  refine Finset.mem_filter.mpr ⟨hA, ?_, ?_⟩
  · have h := owner_mono R S (Finset.mem_powerset.mp hA)
    change owner R S A ≤ lastGroup R S 0 at h
    have hz := last_le (S := S) hzero
    omega
  · intro i hi
    have := (Finset.mem_filter.mp hi).2.1
    omega

private lemma half_pow_le {i j : ℕ} (h : i ≤ j) :
    (1 / 2 : ℚ) ^ j ≤ (1 / 2 : ℚ) ^ i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private lemma half_pow_mul {t s : ℕ} (h : t ≤ s) :
    (1 / 2 : ℚ) ^ t * 2 ^ s = 2 ^ (s - t) := by
  have he : (2 : ℚ) ^ s = 2 ^ t * 2 ^ (s - t) := by
    rw [← pow_add, show t + (s - t) = s by omega]
  rw [he, ← mul_assoc, ← mul_pow]
  norm_num

private lemma birth_cell_bound {R : Finset ℕ} {S : ℕ → Finset α}
    {r s : ℕ} (hr : r ∈ R) (hs : (S r).card = s)
    (hf : fresh R S r ≠ ∅) :
    charge R S r * (2 : ℚ) ^ s ≤ ((cell R S r).card : ℚ) := by
  have hl := last_birth hr hf
  have hsub : (S r).powerset ⊆
      cell R S r ∪ (S r \ fresh R S r).powerset := by
    intro A hA
    have ha := Finset.mem_powerset.mp hA
    by_cases h : (A ∩ fresh R S r).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hxa, hxf⟩ := Finset.mem_inter.mp hx
      apply Finset.mem_union.mpr
      left
      refine Finset.mem_filter.mpr ⟨hA, ?_, ?_⟩
      · apply le_antisymm (owner_mono R S ha)
        change lastGroup R S r ≤ owner R S A
        rw [hl]
        exact owner_ge hr hxa hxf
      · intro i hi
        obtain ⟨hiR, hir, hie⟩ := Finset.mem_filter.mp hi
        have hi' := last_le (S := S) hiR
        omega
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_powerset.mpr
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨ha hx, fun hxf =>
        h ⟨x, Finset.mem_inter.mpr ⟨hx, hxf⟩⟩⟩
  have hcard := (Finset.card_le_card hsub).trans
    (Finset.card_union_le (cell R S r) (S r \ fresh R S r).powerset)
  have hfs := fresh_subset R S r
  simp only [Finset.card_powerset, Finset.card_sdiff_of_subset hfs, hs] at hcard
  have ht : (fresh R S r).card ≤ s := (Finset.card_le_card hfs).trans_eq hs
  rw [charge, if_pos hf, sub_mul, one_mul, half_pow_mul ht]
  apply sub_le_iff_le_add.mpr
  exact_mod_cast hcard

private lemma forced_cell_bound {R : Finset ℕ} {S : ℕ → Finset α}
    {r s : ℕ} (hs : (S r).card = s)
    (W : Finset α) (hw : W ⊆ S r)
    (ho : owner R S W = lastGroup R S r)
    (hp : ∀ i ∈ prior R S r, ¬ W ⊆ S i) :
    2 ^ (s - W.card) ≤ (cell R S r).card := by
  let T := (S r \ W).powerset
  let f : Finset α → Finset α := fun A => W ∪ A
  have hsub : T.image f ⊆ cell R S r := by
    intro A hA
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hA
    have hu : U ⊆ S r \ W := Finset.mem_powerset.mp hU
    have hwu : W ⊆ f U := Finset.subset_union_left
    have hsu : f U ⊆ S r := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hw hx
      · exact (Finset.mem_sdiff.mp (hu hx)).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsu, ?_, ?_⟩
    · apply le_antisymm (owner_mono R S hsu)
      change lastGroup R S r ≤ owner R S (f U)
      rw [← ho]
      exact owner_mono R S hwu
    · intro i hi h
      exact hp i hi (fun x hx => h (hwu hx))
  have hinj : Set.InjOn f (↑T : Set (Finset α)) := by
    intro U hU V hV he
    have hu : U ⊆ S r \ W := Finset.mem_powerset.mp hU
    have hv : V ⊆ S r \ W := Finset.mem_powerset.mp hV
    apply Finset.Subset.antisymm
    · intro x hx
      have h : x ∈ f U := Finset.mem_union.mpr (.inr hx)
      rw [he] at h
      exact (Finset.mem_union.mp h).resolve_left (Finset.mem_sdiff.mp (hu hx)).2
    · intro x hx
      have h : x ∈ f V := Finset.mem_union.mpr (.inr hx)
      rw [← he] at h
      exact (Finset.mem_union.mp h).resolve_left (Finset.mem_sdiff.mp (hv hx)).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  simpa [T, Finset.card_powerset, Finset.card_sdiff_of_subset hw, hs] using hc

private lemma later_cell_bound {R : Finset ℕ} {S : ℕ → Finset α}
    {r s : ℕ} (hzero : 0 ∈ R) (hr : r ∈ R) (hr0 : r ≠ 0)
    (hs : (S r).card = s) (hf : ¬ fresh R S r ≠ ∅)
    (hinc : ∀ i ∈ R, ∀ j ∈ R, i < j → ¬ (S j \ S 0) ⊆ S i) :
    charge R S r * (2 : ℚ) ^ s ≤ ((cell R S r).card : ℚ) := by
  have hwit : ∀ i ∈ R, i < r → ∃ x ∈ S r \ S 0, x ∉ S i := by
    intro i hi hir
    by_contra hn
    apply hinc i hi r hr hir
    intro x hx
    by_contra hxi
    exact hn ⟨x, hx, hxi⟩
  obtain ⟨y, hy, _⟩ := hwit 0 hzero (by omega)
  obtain ⟨hg, hh⟩ := last_hit hr ⟨y, hy⟩
  obtain ⟨hgR, hg0, _⟩ := group_data hg
  obtain ⟨x, hx⟩ := hh
  obtain ⟨hxr, hxf⟩ := Finset.mem_inter.mp hx
  have hxm : x ∈ S r \ S 0 :=
    Finset.mem_sdiff.mpr ⟨hxr, fresh_out hzero hg0 hxf⟩
  have hex : ∀ i : ℕ, ∃ z : α, i ∈ prior R S r →
      z ∈ S r \ S 0 ∧ z ∉ S i := by
    intro i
    by_cases hi : i ∈ prior R S r
    · obtain ⟨hiR, hir, _⟩ := Finset.mem_filter.mp hi
      obtain ⟨z, hz, hzi⟩ := hwit i hiR hir
      exact ⟨z, fun _ => ⟨hz, hzi⟩⟩
    · exact ⟨x, fun h => (hi h).elim⟩
  choose f hfw using hex
  let W := insert x ((prior R S r).image f)
  have hW : W ⊆ S r \ S 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · exact h.symm ▸ hxm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (hfw i hi).1
  have hWs : W ⊆ S r := fun z hz => (Finset.mem_sdiff.mp (hW hz)).1
  have howner : owner R S W = lastGroup R S r := by
    apply le_antisymm (owner_mono R S hWs)
    exact owner_ge hgR (Finset.mem_insert_self x _) hxf
  have hprior : ∀ i ∈ prior R S r, ¬ W ⊆ S i := by
    intro i hi h
    exact (hfw i hi).2
      (h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hi)))
  have hcard : W.card ≤ min (groupRank R S r) (S r \ S 0).card := by
    apply le_min
    · rw [rank_eq hr]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right Finset.card_image_le 1)
    · exact Finset.card_le_card hW
  have hws : W.card ≤ s := (Finset.card_le_card hWs).trans_eq hs
  have hc := forced_cell_bound hs W hWs howner hprior
  rw [charge, if_neg hf]
  calc
    _ ≤ (1 / 2 : ℚ) ^ W.card * 2 ^ s :=
      mul_le_mul_of_nonneg_right (half_pow_le hcard) (by positivity)
    _ = 2 ^ (s - W.card) := half_pow_mul hws
    _ ≤ ((cell R S r).card : ℚ) := by exact_mod_cast hc

theorem divisor_count (R : Finset ℕ) (S : ℕ → Finset α) (s : ℕ)
    (hzero : 0 ∈ R) (hsize : ∀ r ∈ R, (S r).card = s)
    (hinc : ∀ i ∈ R, ∀ j ∈ R, i < j → ¬ (S j \ S 0) ⊆ S i) :
    (1 + ∑ r ∈ R.erase 0, charge R S r) * (2 : ℚ) ^ s ≤
      ((R.biUnion fun r => (S r).powerset).card : ℚ) := by
  have hsub : R.biUnion (cell R S) ⊆
      R.biUnion (fun r => (S r).powerset) := by
    intro A hA
    obtain ⟨r, hr, ha⟩ := Finset.mem_biUnion.mp hA
    exact Finset.mem_biUnion.mpr ⟨r, hr, (Finset.mem_filter.mp ha).1⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (cell_disjoint R S)] at hc
  have h0 : (2 : ℚ) ^ s = ((cell R S 0).card : ℚ) := by
    rw [zero_cell hzero, Finset.card_powerset, hsize 0 hzero]
    norm_cast
  have hpos : ∀ r ∈ R.erase 0,
      charge R S r * (2 : ℚ) ^ s ≤ ((cell R S r).card : ℚ) := by
    intro r hr
    obtain ⟨hr0, hrR⟩ := Finset.mem_erase.mp hr
    by_cases hf : fresh R S r ≠ ∅
    · exact birth_cell_bound hrR (hsize r hrR) hf
    · exact later_cell_bound hzero hrR hr0 (hsize r hrR) hf hinc
  rw [add_mul, one_mul, Finset.sum_mul]
  calc
    _ ≤ ((cell R S 0).card : ℚ) +
        ∑ r ∈ R.erase 0, ((cell R S r).card : ℚ) :=
      add_le_add h0.le (Finset.sum_le_sum hpos)
    _ = ∑ r ∈ R, ((cell R S r).card : ℚ) := by
      rw [add_comm, Finset.sum_erase_add _ _ hzero]
    _ ≤ ((R.biUnion fun r => (S r).powerset).card : ℚ) := by
      exact_mod_cast hc

private lemma gap_limit {R : Finset ℕ} {D : ℕ}
    (hzero : 0 ∈ R) (hgap : Gaps R D) (A : Finset ℕ) (b : ℕ)
    (hbase : ∀ r ∈ R, r ∉ A → r ≤ b) :
    ∀ r ∈ R, r ≤ b + (A.filter fun i => i ≤ r).card * D := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases hra : r ∈ A
    · by_cases hr0 : r = 0
      · omega
      obtain ⟨p, hp, hpr, hrp⟩ := hgap r hr ⟨0, hzero, by omega⟩
      have hprev := ih p hpr hp
      have hsub : insert r (A.filter fun i => i ≤ p) ⊆
          A.filter fun i => i ≤ r := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_filter.mpr ⟨hra, le_rfl⟩
        · obtain ⟨hia, hip⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hia, by omega⟩
      have hn : r ∉ A.filter fun i => i ≤ p := by
        simp [show ¬ r ≤ p by omega]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn] at hc
      have hmul := Nat.mul_le_mul_right D hc
      rw [Nat.add_mul, one_mul] at hmul
      omega
    · have hb := hbase r hr hra
      omega

private lemma gap_total {R : Finset ℕ} {D : ℕ}
    (hzero : 0 ∈ R) (hgap : Gaps R D) (A : Finset ℕ) (b : ℕ)
    (hbase : ∀ r ∈ R, r ∉ A → r ≤ b) :
    ∀ r ∈ R, r ≤ b + A.card * D := by
  intro r hr
  exact (gap_limit hzero hgap A b hbase r hr).trans
    (Nat.add_le_add_left
      (Nat.mul_le_mul_right D (Finset.card_le_card (Finset.filter_subset _ A))) b)

private lemma prefix_sum_bound (I : Finset ℕ) (f b : ℕ → ℕ)
    (hstep : ∀ q ∈ I,
      (∑ i ∈ I.filter (fun i => i < q), f i) ≤
          b (I.filter (fun i => i < q)).card →
      (∑ i ∈ I.filter (fun i => i < q), f i) + f q ≤
          b ((I.filter (fun i => i < q)).card + 1)) :
    (∑ i ∈ I, f i) ≤ b I.card := by
  have aux : ∀ n : ℕ, ∀ J : Finset ℕ, J ⊆ I →
      (∀ i ∈ J, ∀ j ∈ I, j < i → j ∈ J) →
      J.card = n → (∑ i ∈ J, f i) ≤ b n := by
    intro n
    induction n with
    | zero =>
      intro J _ _ hc
      have he := Finset.card_eq_zero.mp hc
      simp [he]
    | succ n ih =>
      intro J hJI hdown hc
      have hn : J.Nonempty := Finset.card_pos.mp (by omega)
      let q := J.max' hn
      have hq : q ∈ J := J.max'_mem hn
      let K := I.filter fun i => i < q
      have hKI : K ⊆ I := Finset.filter_subset _ _
      have hKJ : K ⊆ J := by
        intro i hi
        obtain ⟨hiI, hiq⟩ := Finset.mem_filter.mp hi
        exact hdown q hq i hiI hiq
      have he : insert q K = J := by
        apply Finset.Subset.antisymm
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hq
          · exact hKJ hi
        · intro i hi
          have hil : i ≤ q := J.le_max' i hi
          rcases hil.eq_or_lt with h | h
          · exact Finset.mem_insert.mpr (.inl h)
          · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hJI hi, h⟩))
      have hqn : q ∉ K := by simp [K]
      have hkc : K.card = n := by
        have h := congrArg Finset.card he
        rw [Finset.card_insert_of_notMem hqn, hc] at h
        omega
      have hkdown : ∀ i ∈ K, ∀ j ∈ I, j < i → j ∈ K := by
        intro i hi j hj hji
        exact Finset.mem_filter.mpr ⟨hj, hji.trans (Finset.mem_filter.mp hi).2⟩
      have hk := ih K hKI hkdown hkc
      have hk' : (∑ i ∈ K, f i) ≤ b K.card := by simpa [hkc] using hk
      have h := hstep q (hJI hq) hk'
      change (∑ i ∈ K, f i) + f q ≤ b (K.card + 1) at h
      rw [← he, Finset.sum_insert hqn, add_comm]
      simpa [hkc] using h
  exact aux I.card I (fun _ h => h) (fun _ _ _ hj _ => hj) rfl

private def geom (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * geom D n + D

private def triangle (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => triangle D n + (n + 1) * D

private lemma marked_cover {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} (hr : r ∈ R) (I : Finset ℕ)
    (hI : ∀ q ∈ groups R S, q ≤ lastGroup R S r → q ∈ I) :
    S r \ S 0 ⊆ I.biUnion (fresh R S) := by
  intro x hx
  obtain ⟨q, hq, hl, hf⟩ := marked_origin hr hx
  exact Finset.mem_biUnion.mpr ⟨q, hI q hq hl, hf⟩

private lemma record_bound {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    {r : ℕ} (hr : r ∈ R) (I : Finset ℕ)
    (hI : ∀ q ∈ groups R S, q ≤ lastGroup R S r → q ∈ I) :
    r ≤ ∑ i ∈ I, weight w (fresh R S i) := by
  calc
    r = weight w (S r \ S 0) := (hweight r hr).symm
    _ ≤ weight w (I.biUnion (fresh R S)) :=
      weight_mono w (marked_cover hr I hI)
    _ ≤ _ := weight_biUnion_le w I (fresh R S)

private lemma fresh_weight_le {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} (hzero : 0 ∈ R)
    (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    {r : ℕ} (hr : r ∈ groups R S) :
    weight w (fresh R S r) ≤ r := by
  obtain ⟨hrR, hr0, _⟩ := group_data hr
  have hs : fresh R S r ⊆ S r \ S 0 := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨fresh_subset R S r hx, fresh_out hzero hr0 hx⟩
  exact (weight_mono w hs).trans_eq (hweight r hrR)

private lemma many_records {R : Finset ℕ} {D : ℕ}
    (hzero : 0 ∈ R) (hgap : Gaps R D)
    (hlarge : ∃ r ∈ R, 10 * D < r) :
    11 ≤ (R.erase 0).card := by
  obtain ⟨r, hr, hl⟩ := hlarge
  have h := gap_total hzero hgap (R.erase 0) 0 (by
    intro i hi hn
    by_contra! hit
    exact hn (Finset.mem_erase.mpr ⟨by omega, hi⟩)) r hr
  by_contra! hc
  have hm := Nat.mul_le_mul_right D (show (R.erase 0).card ≤ 10 by omega)
  omega

private lemma many_groups {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} {D : ℕ} (hzero : 0 ∈ R) (hgap : Gaps R D)
    (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    (hlarge : ∃ r ∈ R, 10 * D < r) :
    4 ≤ (groups R S).card := by
  let G := groups R S
  let f := fun i => weight w (fresh R S i)
  have hsum : (∑ i ∈ G, f i) ≤ geom D G.card := by
    apply prefix_sum_bound
    intro q hq ih
    obtain ⟨hqR, hq0, _⟩ := group_data hq
    obtain ⟨p, hp, hpq, hqp⟩ := hgap q hqR ⟨0, hzero, by omega⟩
    have hp' := record_bound hweight hp (G.filter fun i => i < q) (by
      intro i hi hil
      have hl := last_le (S := S) hp
      exact Finset.mem_filter.mpr ⟨hi, by omega⟩)
    have hf : f q ≤ q := fresh_weight_le hzero hweight hq
    change p ≤ ∑ i ∈ G.filter (fun i => i < q), f i at hp'
    rw [geom]
    omega
  obtain ⟨r, hr, hl⟩ := hlarge
  have hb := record_bound hweight hr G (fun _ hi _ => hi)
  have hu : 10 * D < geom D G.card := hl.trans_le (hb.trans hsum)
  change 4 ≤ G.card
  by_contra! hn
  generalize G.card = n at hn hu
  interval_cases n <;> simp [geom] at hu <;> omega

private lemma marked_nonempty {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    {r : ℕ} (hr : r ∈ R.erase 0) :
    (S r \ S 0).Nonempty := by
  obtain ⟨hr0, hrR⟩ := Finset.mem_erase.mp hr
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  have he := hweight r hrR
  simp [h, weight] at he
  omega

private lemma single_extra_group_impossible {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} {D : ℕ} (hzero : 0 ∈ R) (hgap : Gaps R D)
    (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    (hlarge : ∃ r ∈ R, 10 * D < r)
    (hg : (groups R S).card = 4)
    (j : ℕ) (hj : j ∈ groups R S)
    (hall : ∀ r ∈ extras R S, lastGroup R S r = j) : False := by
  let G := groups R S
  let I := G.filter fun i => i ≤ j
  let f := fun i => weight w (fresh R S i)
  have hiG : I ⊆ G := Finset.filter_subset _ _
  have hearly : ∀ p ∈ R.erase 0, p ≤ j → p ∈ I := by
    intro p hp hpj
    by_cases hpg : p ∈ G
    · exact Finset.mem_filter.mpr ⟨hpg, hpj⟩
    · have hpe : p ∈ extras R S := Finset.mem_sdiff.mpr ⟨hp, hpg⟩
      have hlast := hall p hpe
      have hle := last_le (S := S) (Finset.mem_erase.mp hp).2
      have he : p = j := by omega
      subst p
      exact Finset.mem_filter.mpr ⟨hj, le_rfl⟩
  have hbound := gap_limit hzero hgap (R.erase 0) 0 (by
    intro i hi hn
    by_contra! hit
    exact hn (Finset.mem_erase.mpr ⟨by omega, hi⟩))
  have hsum : (∑ i ∈ I, f i) ≤ triangle D I.card := by
    apply prefix_sum_bound
    intro q hq ih
    obtain ⟨hqG, hqj⟩ := Finset.mem_filter.mp hq
    have hqR := (group_data hqG).1
    have hq' := hbound q hqR
    have hsub : ((R.erase 0).filter fun i => i ≤ q) ⊆
        insert q (I.filter fun i => i < q) := by
      intro i hi
      obtain ⟨hip, hiq⟩ := Finset.mem_filter.mp hi
      rcases hiq.eq_or_lt with he | hlt
      · exact Finset.mem_insert.mpr (.inl he)
      · exact Finset.mem_insert.mpr (.inr
          (Finset.mem_filter.mpr ⟨hearly i hip (hiq.trans hqj), hlt⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hm := Nat.mul_le_mul_right D hc
    have hf : f q ≤ q := fresh_weight_le hzero hweight hqG
    rw [triangle]
    omega
  have hbase : ∀ r ∈ R, r ∉ G \ I → r ≤ triangle D I.card := by
    intro r hr hn
    by_cases hr0 : r = 0
    · omega
    have hl : lastGroup R S r ≤ j := by
      by_cases hrg : r ∈ G
      · have hri : r ∈ I := by
          by_contra h
          exact hn (Finset.mem_sdiff.mpr ⟨hrg, h⟩)
        exact (last_le hr).trans (Finset.mem_filter.mp hri).2
      · have hre : r ∈ extras R S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr0, hr⟩, hrg⟩
        exact (hall r hre).le
    have hb := record_bound hweight hr I (by
      intro i hi hil
      exact Finset.mem_filter.mpr ⟨hi, hil.trans hl⟩)
    exact hb.trans hsum
  obtain ⟨r, hr, hl⟩ := hlarge
  have hu := gap_total hzero hgap (G \ I) (triangle D I.card) hbase r hr
  have hg' : G.card = 4 := hg
  rw [Finset.card_sdiff_of_subset hiG, hg'] at hu
  have hi : I.card ≤ 4 := (Finset.card_le_card hiG).trans_eq hg'
  generalize I.card = n at hi hu
  interval_cases n <;> simp [triangle] at hu <;> omega

private lemma extra_price {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} (hr : r ∈ extras R S) :
    charge R S r =
      (1 / 2 : ℚ) ^ min (groupRank R S r) (S r \ S 0).card := by
  obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hr
  have hf : ¬ fresh R S r ≠ ∅ :=
    fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩)
  rw [charge, if_neg hf]

private lemma extra_rank_cost {R : Finset ℕ} {S : ℕ → Finset α}
    {r k : ℕ} (hr : r ∈ extras R S) (hk : groupRank R S r ≤ k) :
    (1 / 2 : ℚ) ^ k ≤ charge R S r := by
  rw [extra_price hr]
  exact half_pow_le ((min_le_left _ _).trans hk)

private lemma extra_size_cost {R : Finset ℕ} {S : ℕ → Finset α}
    {r k : ℕ} (hr : r ∈ extras R S) (hk : (S r \ S 0).card ≤ k) :
    (1 / 2 : ℚ) ^ k ≤ charge R S r := by
  rw [extra_price hr]
  exact half_pow_le ((min_le_right _ _).trans hk)

private lemma birth_price {R : Finset ℕ} {S : ℕ → Finset α}
    {r k : ℕ} (hr : r ∈ groups R S) (hk : k ≤ (fresh R S r).card) :
    1 - (1 / 2 : ℚ) ^ k ≤ charge R S r := by
  rw [charge, if_pos (group_data hr).2.2]
  exact sub_le_sub_left (half_pow_le hk) 1

private lemma rank_estimate {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} (hzero : 0 ∈ R)
    (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    {r : ℕ} (hr : r ∈ extras R S) (T : Finset ℕ)
    (hT : ∀ i ∈ extras R S, i < r →
      lastGroup R S i = lastGroup R S r → i ∈ T) :
    groupRank R S r ≤ T.card + 2 := by
  have hp := (Finset.mem_sdiff.mp hr).1
  have hrR := (Finset.mem_erase.mp hp).2
  have hg := (last_hit hrR (marked_nonempty hweight hp)).1
  have hl0 := (group_data hg).2.1
  have hsub : prior R S r ⊆ insert (lastGroup R S r) T := by
    intro i hi
    obtain ⟨hiR, hir, hil⟩ := Finset.mem_filter.mp hi
    have hi0 : i ≠ 0 := by
      intro he
      subst i
      have hz := last_le (S := S) hzero
      omega
    by_cases hig : i ∈ groups R S
    · have he := last_birth hiR (group_data hig).2.2
      exact Finset.mem_insert.mpr (.inl (he.symm.trans hil))
    · have hie : i ∈ extras R S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hi0, hiR⟩, hig⟩
      exact Finset.mem_insert.mpr (.inr (hT i hie hir hil))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [rank_eq hrR]
  omega

private def firstExtras (R : Finset ℕ) (S : ℕ → Finset α) : Finset ℕ :=
  (extras R S).filter fun r =>
    ∀ i ∈ extras R S, lastGroup R S i = lastGroup R S r → r ≤ i

private lemma first_exists {R : Finset ℕ} {S : ℕ → Finset α}
    {r : ℕ} (hr : r ∈ extras R S) :
    ∃ i ∈ firstExtras R S, lastGroup R S i = lastGroup R S r := by
  let T := (extras R S).filter fun i => lastGroup R S i = lastGroup R S r
  have hn : T.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  let i := T.min' hn
  have hi : i ∈ T := T.min'_mem hn
  obtain ⟨hie, hil⟩ := Finset.mem_filter.mp hi
  refine ⟨i, Finset.mem_filter.mpr ⟨hie, ?_⟩, hil⟩
  intro j hj hjl
  exact T.min'_le j (Finset.mem_filter.mpr ⟨hj, hjl.trans hil⟩)

private lemma first_unique {R : Finset ℕ} {S : ℕ → Finset α}
    {i j : ℕ} (hi : i ∈ firstExtras R S) (hj : j ∈ firstExtras R S)
    (he : lastGroup R S i = lastGroup R S j) : i = j := by
  obtain ⟨hie, hmin⟩ := Finset.mem_filter.mp hi
  obtain ⟨hje, hmin'⟩ := Finset.mem_filter.mp hj
  exact le_antisymm (hmin j hje he.symm) (hmin' i hie he)

private lemma first_cost {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} (hzero : 0 ∈ R)
    (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    {r : ℕ} (hr : r ∈ firstExtras R S) :
    (1 / 4 : ℚ) ≤ charge R S r := by
  obtain ⟨hre, hmin⟩ := Finset.mem_filter.mp hr
  have hk := rank_estimate hzero hweight hre ∅ (by
    intro i hi hir hil
    have := hmin i hi hil
    omega)
  have hk' : groupRank R S r ≤ 2 := by simpa using hk
  have h := extra_rank_cost hre hk'
  norm_num at h
  exact h

private lemma second_cost {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} (hzero : 0 ∈ R)
    (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    (hn : (extras R S \ firstExtras R S).Nonempty) :
    ∃ r ∈ extras R S \ firstExtras R S, (1 / 8 : ℚ) ≤ charge R S r := by
  let C := extras R S \ firstExtras R S
  let r := C.min' hn
  have hr : r ∈ C := C.min'_mem hn
  have hre := (Finset.mem_sdiff.mp hr).1
  obtain ⟨j, hj, hjl⟩ := first_exists hre
  have hk := rank_estimate hzero hweight hre {j} (by
    intro i hi hir hil
    have hia : i ∈ firstExtras R S := by
      by_contra h
      have hic : i ∈ C := Finset.mem_sdiff.mpr ⟨hi, h⟩
      have hri : r ≤ i := C.min'_le i hic
      omega
    exact Finset.mem_singleton.mpr (first_unique hia hj (hil.trans hjl.symm)))
  have hk' : groupRank R S r ≤ 3 := by simpa using hk
  have h := extra_rank_cost hre hk'
  norm_num at h
  exact ⟨r, hr, h⟩

private lemma two_first_extras {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} {D : ℕ} (hzero : 0 ∈ R) (hgap : Gaps R D)
    (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    (hlarge : ∃ r ∈ R, 10 * D < r)
    (hg : (groups R S).card = 4)
    (hn : (firstExtras R S).Nonempty) :
    2 ≤ (firstExtras R S).card := by
  by_contra! hc
  obtain ⟨a, ha⟩ := hn
  have hae := (Finset.mem_filter.mp ha).1
  have hap := (Finset.mem_sdiff.mp hae).1
  have haR := (Finset.mem_erase.mp hap).2
  have hj := (last_hit haR (marked_nonempty hweight hap)).1
  apply single_extra_group_impossible hzero hgap hweight hlarge hg
    (lastGroup R S a) hj
  intro r hr
  obtain ⟨i, hi, hil⟩ := first_exists hr
  have he : i = a := by
    by_contra h
    have hs : ({i, a} : Finset ℕ) ⊆ firstExtras R S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact ha
    have hcard := Finset.card_le_card hs
    simp [h] at hcard
    omega
  subst i
  exact hil.symm

private lemma sum_floor (T : Finset ℕ) (f : ℕ → ℚ) (c : ℚ)
    (h : ∀ i ∈ T, c ≤ f i) :
    (T.card : ℚ) * c ≤ ∑ i ∈ T, f i := by
  have hs := Finset.sum_le_sum h
  simpa using hs

private lemma sum_bonus (T U : Finset ℕ) (f : ℕ → ℚ)
    (c d : ℚ) (hsub : U ⊆ T)
    (hc : ∀ i ∈ T, c ≤ f i) (hd : ∀ i ∈ U, d ≤ f i) :
    (T.card : ℚ) * c + (U.card : ℚ) * (d - c) ≤ ∑ i ∈ T, f i := by
  have h1 := sum_floor (T \ U) f c (fun i hi => hc i (Finset.mem_sdiff.mp hi).1)
  have h2 := sum_floor U f d hd
  have he : (∑ i ∈ T \ U, f i) + (∑ i ∈ U, f i) = ∑ i ∈ T, f i :=
    Finset.sum_sdiff hsub
  rw [Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)] at h1
  rw [← he]
  linarith

private lemma sum_one_bonus (T : Finset ℕ) (f : ℕ → ℚ)
    (c d : ℚ) (hc : ∀ i ∈ T, c ≤ f i) {j : ℕ}
    (hj : j ∈ T) (hd : d ≤ f j) :
    (T.card : ℚ) * c + (d - c) ≤ ∑ i ∈ T, f i := by
  have h := sum_bonus T {j} f c d (Finset.singleton_subset_iff.mpr hj) hc
    (by
      intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      exact hd)
  simpa using h

private def bigGroups (R : Finset ℕ) (S : ℕ → Finset α) : Finset ℕ :=
  (groups R S).filter fun i => 2 ≤ (fresh R S i).card

private lemma group_half {R : Finset ℕ} {S : ℕ → Finset α}
    {i : ℕ} (hi : i ∈ groups R S) :
    (1 / 2 : ℚ) ≤ charge R S i := by
  have ht : 1 ≤ (fresh R S i).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (group_data hi).2.2)
  have h := birth_price hi ht
  norm_num at h
  exact h

private lemma group_sum_bound (R : Finset ℕ) (S : ℕ → Finset α) :
    ((groups R S).card : ℚ) * (1 / 2) +
      ((bigGroups R S).card : ℚ) * (1 / 4) ≤
        ∑ i ∈ groups R S, charge R S i := by
  have hsub : bigGroups R S ⊆ groups R S := Finset.filter_subset _ _
  have h := sum_bonus (groups R S) (bigGroups R S) (charge R S)
    (1 / 2) (3 / 4) hsub (fun _ hi => group_half hi) (by
      intro i hi
      obtain ⟨hig, ht⟩ := Finset.mem_filter.mp hi
      have hp := birth_price hig ht
      norm_num at hp
      exact hp)
  norm_num at h
  exact h

private lemma small_group_sizes {R : Finset ℕ} {S : ℕ → Finset α}
    (h : (∑ i ∈ groups R S, charge R S i) <
      ((groups R S).card : ℚ) * (1 / 2) + 3 / 8) :
    ∀ i ∈ groups R S, (fresh R S i).card ≤ 2 := by
  intro i hi
  by_contra! ht
  have ht' : 3 ≤ (fresh R S i).card := by omega
  have hp := birth_price hi ht'
  norm_num at hp
  have hs := sum_one_bonus (groups R S) (charge R S)
    (1 / 2) (7 / 8) (fun _ hj => group_half hj) hi hp
  linarith

private lemma letter_bound {R : Finset ℕ} {S : ℕ → Finset α}
    (ht : ∀ i ∈ groups R S, (fresh R S i).card ≤ 2) :
    ((groups R S).biUnion (fresh R S)).card ≤
      (groups R S).card + (bigGroups R S).card := by
  let G := groups R S
  let B := bigGroups R S
  let f := fun i => (fresh R S i).card
  have hsub : B ⊆ G := Finset.filter_subset _ _
  have h1 : (∑ i ∈ G \ B, f i) ≤ (G \ B).card := by
    calc
      _ ≤ ∑ _i ∈ G \ B, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hig, hib⟩ := Finset.mem_sdiff.mp hi
        have hn : ¬ 2 ≤ (fresh R S i).card :=
          fun h => hib (Finset.mem_filter.mpr ⟨hig, h⟩)
        change (fresh R S i).card ≤ 1
        omega
      _ = _ := by simp
  have h2 : (∑ i ∈ B, f i) ≤ B.card * 2 := by
    calc
      _ ≤ ∑ _i ∈ B, (2 : ℕ) :=
        Finset.sum_le_sum (fun i hi => ht i (hsub hi))
      _ = _ := by simp
  have he : (∑ i ∈ G \ B, f i) + (∑ i ∈ B, f i) = ∑ i ∈ G, f i :=
    Finset.sum_sdiff hsub
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsub] at h1
  have hu : (G.biUnion (fresh R S)).card ≤ ∑ i ∈ G, f i := by
    simpa [weight, f] using
      (weight_biUnion_le (fun _ : α => 1) G (fresh R S))
  change (G.biUnion (fresh R S)).card ≤ G.card + B.card
  omega

private lemma four_letter_cost {R : Finset ℕ} {S : ℕ → Finset α}
    {w : α → ℕ} (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    (C : Finset ℕ) (hC : C ⊆ extras R S)
    (hu : ((groups R S).biUnion (fresh R S)).card ≤ 4) :
    (C.card : ℚ) * (1 / 8) - 1 / 16 ≤ ∑ i ∈ C, charge R S i := by
  let U := (groups R S).biUnion (fresh R S)
  have hR : ∀ i ∈ C, i ∈ R := by
    intro i hi
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hC hi)).1).2
  have hs : ∀ i ∈ C, S i \ S 0 ⊆ U := by
    intro i hi
    exact marked_cover (hR i hi) (groups R S) (fun _ h _ => h)
  have hsize : ∀ i ∈ C, (S i \ S 0).card ≤ 4 := by
    intro i hi
    exact (Finset.card_le_card (hs i hi)).trans hu
  have heq : ∀ i ∈ C, 4 ≤ (S i \ S 0).card → S i \ S 0 = U := by
    intro i hi h4
    exact Finset.eq_of_subset_of_card_le (hs i hi) (hu.trans h4)
  by_cases hex : ∃ j ∈ C, 4 ≤ (S j \ S 0).card
  · obtain ⟨j, hj, hj4⟩ := hex
    have hjc := extra_size_cost (hC hj) (hsize j hj)
    norm_num at hjc
    have hrest : ∀ i ∈ C.erase j, (1 / 8 : ℚ) ≤ charge R S i := by
      intro i hi
      obtain ⟨hne, hiC⟩ := Finset.mem_erase.mp hi
      have h3 : (S i \ S 0).card ≤ 3 := by
        by_contra! h4
        have hei := heq i hiC (by omega)
        have hej := heq j hj hj4
        have hwi := hweight i (hR i hiC)
        have hwj := hweight j (hR j hj)
        rw [hei] at hwi
        rw [hej] at hwj
        exact hne (hwi.symm.trans hwj)
      have h := extra_size_cost (hC hiC) h3
      norm_num at h
      exact h
    have hsum := sum_floor (C.erase j) (charge R S) (1 / 8) hrest
    have hcard : ((C.erase j).card : ℚ) + 1 = (C.card : ℚ) := by
      exact_mod_cast Finset.card_erase_add_one hj
    have htotal := Finset.sum_erase_add C (charge R S) hj
    linarith
  · have hrest : ∀ i ∈ C, (1 / 8 : ℚ) ≤ charge R S i := by
      intro i hi
      have h3 : (S i \ S 0).card ≤ 3 := by
        by_contra! h4
        exact hex ⟨i, hi, by omega⟩
      have h := extra_size_cost (hC hi) h3
      norm_num at h
      exact h
    have hsum := sum_floor C (charge R S) (1 / 8) hrest
    linarith

private lemma five_letter_cost {R : Finset ℕ} {S : ℕ → Finset α}
    (C : Finset ℕ) (hC : C ⊆ extras R S)
    (hu : ((groups R S).biUnion (fresh R S)).card ≤ 5)
    (hsecond : ∃ r ∈ C, (1 / 8 : ℚ) ≤ charge R S r) :
    (C.card : ℚ) * (1 / 32) + 3 / 32 ≤ ∑ i ∈ C, charge R S i := by
  obtain ⟨j, hj, hjc⟩ := hsecond
  have hfloor : ∀ i ∈ C, (1 / 32 : ℚ) ≤ charge R S i := by
    intro i hi
    have hiR := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hC hi)).1).2
    have hs := marked_cover hiR (groups R S) (fun _ h _ => h)
    have hc := (Finset.card_le_card hs).trans hu
    have h := extra_size_cost (hC hi) hc
    norm_num at h
    exact h
  have h := sum_one_bonus C (charge R S) (1 / 32) (1 / 8) hfloor hj hjc
  linarith

set_option maxHeartbeats 1600000 in
theorem large_weight_charge (R : Finset ℕ) (S : ℕ → Finset α)
    (w : α → ℕ) (D : ℕ) (hzero : 0 ∈ R) (hgap : Gaps R D)
    (hweight : ∀ r ∈ R, weight w (S r \ S 0) = r)
    (hlarge : ∃ r ∈ R, 10 * D < r) :
    (3 : ℚ) ≤ ∑ r ∈ R.erase 0, charge R S r := by
  let P := R.erase 0
  let G := groups R S
  let E := extras R S
  let A := firstExtras R S
  let C := E \ A
  let B := bigGroups R S
  let f := charge R S
  have hGP : G ⊆ P := Finset.filter_subset _ _
  have hAE : A ⊆ E := Finset.filter_subset _ _
  have hCE : C ⊆ E := Finset.sdiff_subset
  have hEG : E.card + G.card = P.card := by
    change (P \ G).card + G.card = P.card
    rw [Finset.card_sdiff_of_subset hGP]
    have := Finset.card_le_card hGP
    omega
  have hCA : C.card + A.card = E.card := by
    change (E \ A).card + A.card = E.card
    rw [Finset.card_sdiff_of_subset hAE]
    have := Finset.card_le_card hAE
    omega
  have hn : 11 ≤ P.card := many_records hzero hgap hlarge
  have hg : 4 ≤ G.card := many_groups hzero hgap hweight hlarge
  have hcount : 11 ≤ G.card + A.card + C.card := by omega
  have hcountQ : (11 : ℚ) ≤ (G.card : ℚ) + A.card + C.card := by
    exact_mod_cast hcount
  have hgQ : (4 : ℚ) ≤ G.card := by exact_mod_cast hg
  have hX : (G.card : ℚ) * (1 / 2) + (B.card : ℚ) * (1 / 4) ≤
      ∑ i ∈ G, f i := group_sum_bound R S
  have hX0 : (G.card : ℚ) * (1 / 2) ≤ ∑ i ∈ G, f i :=
    sum_floor G f (1 / 2) (fun _ hi => group_half hi)
  have hY : (A.card : ℚ) * (1 / 4) ≤ ∑ i ∈ A, f i :=
    sum_floor A f (1 / 4) (fun _ hi => first_cost hzero hweight hi)
  have hfloor : ∀ i ∈ C, (0 : ℚ) ≤ f i := by
    intro i hi
    change 0 ≤ charge R S i
    rw [extra_price (hCE hi)]
    positivity
  have hZ0 : (0 : ℚ) ≤ ∑ i ∈ C, f i := Finset.sum_nonneg hfloor
  have hsplitG : (∑ i ∈ E, f i) + (∑ i ∈ G, f i) = ∑ i ∈ P, f i :=
    Finset.sum_sdiff hGP
  have hsplitA : (∑ i ∈ C, f i) + (∑ i ∈ A, f i) = ∑ i ∈ E, f i :=
    Finset.sum_sdiff hAE
  by_contra! hbad
  change (∑ i ∈ P, f i) < 3 at hbad
  have htotal : (∑ i ∈ G, f i) + (∑ i ∈ A, f i) + (∑ i ∈ C, f i) < 3 := by
    linarith only [hbad, hsplitG, hsplitA]
  have ha0 : (0 : ℚ) ≤ A.card := by positivity
  have hg5 : G.card ≤ 5 := by
    by_contra! h
    have hq : (6 : ℚ) ≤ G.card := by
      exact_mod_cast (show 6 ≤ G.card by omega)
    linarith only [htotal, hX0, hY, hZ0, ha0, hq]
  have ha3 : A.card ≤ 3 := by
    by_contra! h
    have hq : (4 : ℚ) ≤ A.card := by
      exact_mod_cast (show 4 ≤ A.card by omega)
    linarith only [htotal, hX0, hY, hZ0, hgQ, hq]
  have hepos : E.Nonempty := Finset.card_pos.mp (by omega)
  have hapos : A.Nonempty := by
    obtain ⟨i, hi⟩ := hepos
    obtain ⟨j, hj, _⟩ := first_exists (R := R) (S := S) hi
    exact ⟨j, hj⟩
  have ha1 : 1 ≤ A.card := Finset.card_pos.mpr hapos
  have ha1Q : (1 : ℚ) ≤ A.card := by exact_mod_cast ha1
  have hcn : C.Nonempty := Finset.card_pos.mp (by omega)
  have hsecond : ∃ r ∈ C, (1 / 8 : ℚ) ≤ f r :=
    second_cost hzero hweight hcn
  have hZ1 : (1 / 8 : ℚ) ≤ ∑ i ∈ C, f i := by
    obtain ⟨j, hj, hjc⟩ := hsecond
    have h := sum_one_bonus C f 0 (1 / 8) hfloor hj hjc
    simpa using h
  have ha2 : G.card = 4 → 2 ≤ A.card := by
    intro h4
    exact two_first_extras hzero hgap hweight hlarge h4 hapos
  have hcases :
      ((G.card : ℚ) = 4 ∧ (2 : ℚ) ≤ A.card) ∨ (G.card : ℚ) = 5 := by
    by_cases h4 : G.card = 4
    · left
      constructor
      · exact_mod_cast h4
      · exact_mod_cast ha2 h4
    · right
      exact_mod_cast (show G.card = 5 by omega)
  have hXlt : (∑ i ∈ G, f i) < (G.card : ℚ) * (1 / 2) + 3 / 8 := by
    rcases hcases with ⟨h4, h2⟩ | h5
    · linarith only [htotal, hY, hZ1, h4, h2]
    · linarith only [htotal, hY, hZ1, h5, ha1Q]
  have ht : ∀ i ∈ G, (fresh R S i).card ≤ 2 := small_group_sizes hXlt
  have hu : (G.biUnion (fresh R S)).card ≤ G.card + B.card :=
    letter_bound ht
  have hgb : G.card + B.card ≤ 5 := by
    by_contra! h
    have hq : (6 : ℚ) ≤ (G.card : ℚ) + B.card := by
      exact_mod_cast (show 6 ≤ G.card + B.card by omega)
    rcases hcases with ⟨h4, h2⟩ | h5
    · linarith only [htotal, hX, hY, hZ1, h4, h2, hq]
    · linarith only [htotal, hX, hY, hZ1, h5, ha1Q, hq]
  by_cases h4 : G.card + B.card ≤ 4
  · have hg4 : G.card = 4 := by omega
    have hg4Q : (G.card : ℚ) = 4 := by exact_mod_cast hg4
    have ha2Q : (2 : ℚ) ≤ A.card := by exact_mod_cast ha2 hg4
    have hZ4 : (C.card : ℚ) * (1 / 8) - 1 / 16 ≤ ∑ i ∈ C, f i :=
      four_letter_cost hweight C hCE (hu.trans h4)
    linarith only [htotal, hX0, hY, hZ4, hcountQ, hg4Q, ha2Q]
  · have hgbQ : (G.card : ℚ) + B.card = 5 := by
      exact_mod_cast (show G.card + B.card = 5 by omega)
    have hZ5 : (C.card : ℚ) * (1 / 32) + 3 / 32 ≤ ∑ i ∈ C, f i :=
      five_letter_cost C hCE (hu.trans hgb) hsecond
    rcases hcases with ⟨hg4, ha2'⟩ | hg5'
    · linarith only [htotal, hX, hY, hZ5, hcountQ, hgbQ, hg4, ha2']
    · linarith only [htotal, hX, hY, hZ5, hcountQ, hgbQ, hg5', ha1Q]

set_option maxHeartbeats 800000 in
theorem range_count (F : Finset (Finset α)) (w : α → ℕ) (s L : ℕ)
    (hdown : ∀ A ∈ F, ∀ B : Finset α, B ⊆ A → B ∈ F)
    (hdim : F.card < 4 * 2 ^ s)
    (hsmall : ∃ b ∈ (layer F s).image (weight w), b ≤ L)
    (hgap : Gaps ((layer F s).image (weight w)) (L + 1)) :
    ∀ b ∈ (layer F s).image (weight w), b ≤ 21 * L + 10 := by
  let E := layer F s
  obtain ⟨b₀, hb₀, hb₀L⟩ := hsmall
  obtain ⟨B, hB, hBw⟩ := Finset.mem_image.mp hb₀
  have hBL : weight w B ≤ L := hBw.trans_le hb₀L
  let R := E.image (fun A => weight w (A \ B))
  let D := L + (L + 1)
  have hzero : 0 ∈ R :=
    Finset.mem_image.mpr ⟨B, hB, by simp [weight]⟩
  have hmgap : Gaps R D := marked_gaps E w B L (L + 1) hB hBL hgap
  have hrep : ∀ r : ℕ, ∃ A : Finset α,
      (r = 0 → A = B) ∧ (r ∈ R → A ∈ E ∧ weight w (A \ B) = r) := by
    intro r
    by_cases hr0 : r = 0
    · subst r
      exact ⟨B, fun _ => rfl, fun _ => ⟨hB, by simp [weight]⟩⟩
    · by_cases hr : r ∈ R
      · obtain ⟨A, hA, he⟩ := Finset.mem_image.mp hr
        exact ⟨A, fun h => (hr0 h).elim, fun _ => ⟨hA, he⟩⟩
      · exact ⟨B, fun _ => rfl, fun h => (hr h).elim⟩
  choose S hS using hrep
  have hS0 : S 0 = B := (hS 0).1 rfl
  have hSE : ∀ r ∈ R, S r ∈ E := fun r hr => ((hS r).2 hr).1
  have hweight : ∀ r ∈ R, weight w (S r \ S 0) = r := by
    intro r hr
    rw [hS0]
    exact ((hS r).2 hr).2
  have hsize : ∀ r ∈ R, (S r).card = s := by
    intro r hr
    exact (Finset.mem_filter.mp (hSE r hr)).2
  have hSF : ∀ r ∈ R, S r ∈ F := by
    intro r hr
    exact (Finset.mem_filter.mp (hSE r hr)).1
  have hinc : ∀ i ∈ R, ∀ j ∈ R, i < j → ¬ (S j \ S 0) ⊆ S i := by
    intro i hi j hj hij hsub
    have hs : S j \ S 0 ⊆ S i \ S 0 := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hsub hx, (Finset.mem_sdiff.mp hx).2⟩
    have hw := weight_mono w hs
    rw [hweight j hj, hweight i hi] at hw
    omega
  have hu : (R.biUnion fun r => (S r).powerset) ⊆ F := by
    intro A hA
    obtain ⟨r, hr, ha⟩ := Finset.mem_biUnion.mp hA
    exact hdown (S r) (hSF r hr) A (Finset.mem_powerset.mp ha)
  have hdiv := divisor_count R S s hzero hsize hinc
  have hcard : ((R.biUnion fun r => (S r).powerset).card : ℚ) ≤
      (F.card : ℚ) := by
    exact_mod_cast Finset.card_le_card hu
  have hdimQ : (F.card : ℚ) < 4 * (2 : ℚ) ^ s := by
    exact_mod_cast hdim
  have hcost : (∑ r ∈ R.erase 0, charge R S r) < (3 : ℚ) := by
    have h := (hdiv.trans hcard).trans_lt hdimQ
    have hpow : 0 < (2 : ℚ) ^ s := by positivity
    have hc : 1 + (∑ r ∈ R.erase 0, charge R S r) < (4 : ℚ) :=
      (mul_lt_mul_iff_of_pos_right hpow).mp h
    linarith
  have hbound : ∀ r ∈ R, r ≤ 10 * D := by
    intro r hr
    by_contra! h
    have hc := large_weight_charge R S w D hzero hmgap hweight ⟨r, hr, h⟩
    exact (not_le_of_gt hcost) hc
  intro b hb
  obtain ⟨A, hA, hAb⟩ := Finset.mem_image.mp hb
  have hm : weight w (A \ B) ∈ R := Finset.mem_image_of_mem _ hA
  have hbm := hbound _ hm
  have hsplit := weight_split w A B
  unfold D at hbm
  omega

end RankCriteria.PairCount

end

end
