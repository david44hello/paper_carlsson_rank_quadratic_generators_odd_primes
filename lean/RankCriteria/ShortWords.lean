-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ShortWords

open Module

variable {k V M ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M]

private def wordSpan (X : End k M) (B : ι → End k M) (z : M)
    (P : List ι → Prop) : Submodule k M :=
  Submodule.span k {x : M | ∃ l : List ι, P l ∧
    ∃ n : ℕ, (X ^ n) ((l.map B).prod z) = x}

private theorem word_mem (X : End k M) (B : ι → End k M) (z : M)
    (P : List ι → Prop) (l : List ι) (hl : P l) (n : ℕ) :
    (X ^ n) ((l.map B).prod z) ∈ wordSpan X B z P := by
  unfold wordSpan
  exact Submodule.subset_span ⟨l, hl, n, rfl⟩

private theorem wordSpan_le {X : End k M} {B : ι → End k M} {z : M}
    {P : List ι → Prop} {U : Submodule k M}
    (ht : ∀ l, P l → ∀ n : ℕ, (X ^ n) ((l.map B).prod z) ∈ U) :
    wordSpan X B z P ≤ U := by
  unfold wordSpan
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, n, rfl⟩
  exact ht l hl n

private theorem wordSpan_map_le (X : End k M) (B : ι → End k M) (z : M)
    (P : List ι → Prop) :
    (wordSpan X B z P).map X ≤ wordSpan X B z P := by
  have h : wordSpan X B z P ≤ (wordSpan X B z P).comap X := by
    apply wordSpan_le
    intro l hl n
    change X ((X ^ n) ((l.map B).prod z)) ∈ wordSpan X B z P
    have hm := word_mem X B z P l hl (n + 1)
    rw [pow_succ'] at hm
    exact hm
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

private theorem shift_word (X : End k M) (B : ι → End k M)
    (hc : ∀ i, Commute X (B i)) (z : M) (i : ι) (l : List ι) (n : ℕ) :
    B i ((X ^ n) ((l.map B).prod z)) =
      (X ^ n) (((i :: l).map B).prod z) := by
  rw [List.map_cons, List.prod_cons]
  exact congrArg (fun T : End k M => T ((l.map B).prod z))
    ((hc i).pow_left n).eq.symm

private theorem shift_span (X : End k M) (B : ι → End k M)
    (hc : ∀ i, Commute X (B i)) (z : M) (P Q : List ι → Prop)
    (i : ι) (hpq : ∀ l, P l → Q (i :: l)) :
    wordSpan X B z P ≤ (wordSpan X B z Q).comap (B i) := by
  apply wordSpan_le
  intro l hl n
  change B i ((X ^ n) ((l.map B).prod z)) ∈ wordSpan X B z Q
  rw [shift_word X B hc z i l n]
  exact word_mem X B z Q (i :: l) (hpq l hl) n

private theorem dim_bound (X : End k M) (D : Submodule k M) :
    finrank k D ≤ finrank k (D.map X) + finrank k (LinearMap.ker X) := by
  let g : D →ₗ[k] M := X.comp D.subtype
  have hker : finrank k (LinearMap.ker g) ≤ finrank k (LinearMap.ker X) := by
    let j : LinearMap.ker g →ₗ[k] LinearMap.ker X :=
      (D.subtype.comp (LinearMap.ker g).subtype).codRestrict
        (LinearMap.ker X) (fun x => x.property)
    have hj : Function.Injective j := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun u : LinearMap.ker X => (u : M)) hab
    exact LinearMap.finrank_le_finrank_of_injective hj
  have hrange : LinearMap.range g = D.map X := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange] at hsum
  omega

private theorem stabilize (D A : Submodule k M) (S : ℕ → Submodule k M)
    (hmono : Monotone S) (ha : A ≤ S 0) (hsub : ∀ n, S n ≤ D)
    (d : ℕ) (hd : finrank k D ≤ finrank k A + d) :
    ∃ i ≤ d, S (i + 1) ≤ S i := by
  by_contra h
  have hg : ∀ n : ℕ, n ≤ d + 1 → finrank k A + n ≤ finrank k (S n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact Submodule.finrank_mono ha
    | succ n ih =>
      intro hn
      have hn' : n ≤ d := by omega
      have hlt : S n < S (n + 1) := by
        exact lt_of_le_not_ge (hmono (Nat.le_succ n))
          (fun e => h ⟨n, hn', e⟩)
      have hx := Submodule.finrank_lt_finrank_of_lt hlt
      have hy := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hy hx)
  have hw := hg (d + 1) le_rfl
  have he := Submodule.finrank_mono (hsub (d + 1))
  omega

private theorem pow_stable (X : End k M) (F : Submodule k M)
    (hF : ∀ x ∈ F, X x ∈ F) (x : M) (hx : x ∈ F) (n : ℕ) :
    (X ^ n) x ∈ F := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact hx
  | succ n ih =>
    rw [pow_succ']
    exact hF _ ih

private theorem nilpotent_descent (X : End k M) (hn : IsNilpotent X)
    (D F : Submodule k M) (hF : ∀ x ∈ F, X x ∈ F)
    (h : D ≤ D.map X ⊔ F) : D ≤ F := by
  obtain ⟨n, hn⟩ := hn
  have reduce : ∀ m : ℕ, (∀ x ∈ D, (X ^ m) x ∈ F) → D ≤ F := by
    intro m
    induction m with
    | zero =>
      intro h₀ x hx
      rw [pow_zero] at h₀
      exact h₀ x hx
    | succ m ih =>
      intro hm
      apply ih
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h hx)
      obtain ⟨y, hy, rfl⟩ := ha
      rw [map_add]
      have hy' := hm y hy
      rw [pow_succ] at hy'
      exact F.add_mem hy' (pow_stable X F hF b hb m)
  apply reduce n
  intro x _
  rw [hn]
  exact F.zero_mem

theorem invisible (X : End k M) (hn : IsNilpotent X)
    (B : ι → End k M) (hc : ∀ i, Commute X (B i)) (f : M →ₗ[k] V)
    (hs : ∀ z, f z = 0 → f (X z) = 0)
    (d : ℕ) (hd : finrank k (LinearMap.ker X) ≤ d)
    (z : M) (h : ∀ l : List ι, l.length < d → f ((l.map B).prod z) = 0) :
    ∀ l : List ι, f ((l.map B).prod z) = 0 := by
  let D := wordSpan X B z (fun _ => True)
  let A := D.map X
  let F : ℕ → Submodule k M :=
    fun n => wordSpan X B z (fun l => l.length < n)
  let S : ℕ → Submodule k M := fun n => A ⊔ F n
  have hXD : A ≤ D := wordSpan_map_le X B z (fun _ => True)
  have hmonoF : Monotone F := by
    intro i j hij
    apply wordSpan_le
    intro l hl n
    exact word_mem X B z (fun t => t.length < j) l
      (lt_of_lt_of_le hl hij) n
  have hmono : Monotone S := by
    intro i j hij
    exact sup_le_sup (le_refl A) (hmonoF hij)
  have hsub : ∀ n, S n ≤ D := by
    intro n
    refine sup_le hXD ?_
    apply wordSpan_le
    intro l _ m
    exact word_mem X B z (fun _ => True) l trivial m
  have hrank : finrank k D ≤ finrank k A + d := by
    exact (dim_bound X D).trans (Nat.add_le_add le_rfl hd)
  obtain ⟨i, hi, hstep⟩ :=
    stabilize D A S hmono le_sup_left hsub d hrank
  have hBi : ∀ j : ι, ∀ x ∈ S i, B j x ∈ S i := by
    intro j x hx
    refine hstep ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    refine Submodule.mem_sup.mpr ⟨B j a, ?_, B j b, ?_, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := ha
      refine ⟨B j y, ?_, ?_⟩
      · exact (shift_span X B hc z (fun _ => True) (fun _ => True)
          j (fun _ _ => trivial)) hy
      · exact congrArg (fun T : End k M => T y) (hc j).eq
    · exact (shift_span X B hc z (fun l => l.length < i)
        (fun l => l.length < i + 1) j
        (fun _ hl => Nat.succ_lt_succ hl)) hb
  have hall (l : List ι) (n : ℕ) :
      (X ^ n) ((l.map B).prod z) ∈ S i := by
    induction l with
    | nil =>
      refine hstep ?_
      have hle : F (i + 1) ≤ S (i + 1) := le_sup_right
      exact hle (word_mem X B z (fun t => t.length < i + 1)
        [] (Nat.succ_pos i) n)
    | cons j l ih =>
      rw [← shift_word X B hc z j l n]
      exact hBi j _ ih
  have hDS : D ≤ S i := by
    apply wordSpan_le
    intro l _ n
    exact hall l n
  have hk : ∀ x ∈ LinearMap.ker f, X x ∈ LinearMap.ker f := by
    intro x hx
    exact hs x hx
  have hF : F d ≤ LinearMap.ker f := by
    apply wordSpan_le
    intro l hl n
    exact pow_stable X (LinearMap.ker f) hk _ (h l hl) n
  have hcover : D ≤ D.map X ⊔ LinearMap.ker f := by
    refine hDS.trans ((hmono hi).trans ?_)
    exact sup_le_sup (le_refl A) hF
  have hfinal : D ≤ LinearMap.ker f :=
    nilpotent_descent X hn D (LinearMap.ker f) hk hcover
  intro l
  have hm := word_mem X B z (fun _ => True) l trivial 0
  rw [pow_zero] at hm
  exact hfinal hm

end RankCriteria.ShortWords

end
