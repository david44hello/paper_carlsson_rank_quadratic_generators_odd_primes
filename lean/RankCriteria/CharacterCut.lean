-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Nilpotent

@[expose] public section
noncomputable section

namespace RankCriteria.CharacterCut

open Module

variable {k T L : Type*} [Field k] [Infinite k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]

private theorem comap_bound (B : L →ₗ[k] End k T)
    (U : Submodule k (End k T)) (hU : U ≤ LinearMap.range B)
    (c : ℕ) (h : finrank k (LinearMap.range B) ≤ finrank k U + c) :
    finrank k L ≤ finrank k (U.comap B) + c := by
  let P := U.comap B
  let f := B.comp P.subtype
  have hr : LinearMap.range f = U := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact x.property
    · intro y hy
      obtain ⟨x, rfl⟩ := hU hy
      exact ⟨⟨x, hy⟩, rfl⟩
  have hk : LinearMap.ker B ≤ P := by
    intro x hx
    change B x ∈ U
    rw [LinearMap.mem_ker.mp hx]
    exact U.zero_mem
  let g : LinearMap.ker B →ₗ[k] LinearMap.ker f :=
    (Submodule.inclusion hk).codRestrict (LinearMap.ker f) (by
      intro x
      exact x.property)
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker f => z.val.val) hxy
  have hker : finrank k (LinearMap.ker B) ≤ finrank k (LinearMap.ker f) :=
    LinearMap.finrank_le_finrank_of_injective hg
  have hP := f.finrank_range_add_finrank_ker
  rw [hr] at hP
  have hB := B.finrank_range_add_finrank_ker
  change finrank k L ≤ finrank k P + c
  omega

private theorem eval_ker (W : Submodule k (Dual k L)) :
    LinearMap.ker (W.subtype.flip : L →ₗ[k] Dual k W) =
      W.dualCoannihilator := by
  first
  | rfl
  | ext x
    simp [LinearMap.ext_iff]

private theorem mem_coann (W : Submodule k (Dual k L)) (x : L) :
    x ∈ W.dualCoannihilator ↔ ∀ χ ∈ W, χ x = 0 := by
  rw [← eval_ker W, LinearMap.mem_ker]
  constructor
  · intro h χ hχ
    exact LinearMap.congr_fun h (⟨χ, hχ⟩ : W)
  · intro h
    apply LinearMap.ext
    intro χ
    exact h χ.val χ.property

private theorem dual_finrank_aux (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    finrank K (Dual K V) = finrank K V := by
  letI : Module.Free K V := Module.Free.of_basis (Basis.ofVectorSpace K V)
  let e := finBasis K V
  exact (finrank_eq_card_basis e.dualBasis).trans (finrank_eq_card_basis e).symm

private theorem coann_bound (W : Submodule k (Dual k L)) :
    finrank k L ≤ finrank k W.dualCoannihilator + finrank k W := by
  let f : L →ₗ[k] Dual k W := W.subtype.flip
  have hr := f.finrank_range_add_finrank_ker
  have hle : finrank k (LinearMap.range f) ≤ finrank k (Dual k W) :=
    (LinearMap.range f).finrank_le
  have hd : finrank k (Dual k W) = finrank k W :=
    dual_finrank_aux k W
  have hk : LinearMap.ker f = W.dualCoannihilator := eval_ker W
  rw [hk] at hr
  omega

private theorem intersection_bound (P : Submodule k L)
    (W : Submodule k (Dual k L)) (c : ℕ)
    (hP : finrank k L ≤ finrank k P + c) :
    finrank k L ≤
      finrank k (P ⊓ W.dualCoannihilator : Submodule k L) + c + finrank k W := by
  have hW := coann_bound W
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P W.dualCoannihilator
  have hsup : finrank k (P ⊔ W.dualCoannihilator : Submodule k L) ≤
      finrank k L :=
    (P ⊔ W.dualCoannihilator : Submodule k L).finrank_le
  omega

/-- Intersect the pullback of a single nilpotent cut with kernels of
nested character spans. -/
theorem cut (b : ℕ) (hc : ∀ n : ℕ, 0 < n → n ≤ b → (n : k) ≠ 0)
    (B : L →ₗ[k] End k T)
    (hcomm : ∀ u v, Commute (B u) (B v)) (hn : ∀ u, IsNilpotent (B u))
    (R : ℕ → Submodule k (Dual k L)) (hR : Antitone R) :
    ∃ H : ℕ → Submodule k L, Monotone H ∧ ∀ j,
      finrank k L ≤ finrank k (H j) + finrank k T / (b+1) + finrank k (R j) ∧
      (∀ u ∈ H j, ∀ χ ∈ R j, χ u = 0) ∧
      ∀ l : List L, l.length = 2*b+2 → (∀ u ∈ l, u ∈ H j) → (l.map B).prod = 0 := by
  have hcomm' : ∀ x ∈ LinearMap.range B, ∀ y ∈ LinearMap.range B, Commute x y := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact hcomm u v
  have hn' : ∀ x ∈ LinearMap.range B, IsNilpotent x := by
    rintro _ ⟨u, rfl⟩
    exact hn u
  obtain ⟨U, hU, hdim, hprod⟩ :=
    Nilpotent.commuting_cut b hc (LinearMap.range B) hcomm' hn'
  let P := U.comap B
  have hP : finrank k L ≤ finrank k P + finrank k T / (b+1) :=
    comap_bound B U hU _ hdim
  refine ⟨fun j => P ⊓ (R j).dualCoannihilator, ?_, ?_⟩
  · intro i j hij u hu
    refine ⟨hu.1, (mem_coann (R j) u).mpr ?_⟩
    intro χ hχ
    exact (mem_coann (R i) u).mp hu.2 χ (hR hij hχ)
  · intro j
    refine ⟨intersection_bound P (R j) _ hP, ?_, ?_⟩
    · intro u hu
      exact (mem_coann (R j) u).mp hu.2
    · intro l hlen hl
      apply hprod (l.map B)
      · simpa only [List.length_map] using hlen
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact (hl u hu).1

end RankCriteria.CharacterCut

end
