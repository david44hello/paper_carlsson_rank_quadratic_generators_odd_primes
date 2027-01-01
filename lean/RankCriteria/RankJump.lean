-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.RankJump

open Module

variable {k V U : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup U] [Module k U]

private lemma restricted_rank_nullity (A : Submodule k V) (f : V →ₗ[k] U) :
    finrank k (A.map f) + finrank k (A ⊓ LinearMap.ker f : Submodule k V) =
      finrank k A := by
  let φ := f.comp A.subtype
  let K := LinearMap.ker φ
  have hr : LinearMap.range φ = A.map f := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hk : K.map A.subtype = A ⊓ LinearMap.ker f := by
    ext x
    rw [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
  have hd : finrank k K = finrank k (A ⊓ LinearMap.ker f : Submodule k V) := by
    rw [← hk]
    exact (K.equivMapOfInjective A.subtype A.subtype_injective).finrank_eq
  rw [← hr, ← hd]
  exact φ.finrank_range_add_finrank_ker

theorem jump (A C : Submodule k V) (hAC : A ≤ C) (g : End k V) (f : V →ₗ[k] U)
    (hg : A.map g ≤ C) (hs : Disjoint (LinearMap.range g) (LinearMap.ker g))
    (hgf : A.map g ≤ LinearMap.ker f)
    (hk : C ⊓ LinearMap.ker g ≤ LinearMap.ker f) :
    finrank k A + finrank k (C.map f) ≤ finrank k C := by
  have hrg : A.map g ≤ LinearMap.range g := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hy
    exact LinearMap.mem_range.mpr ⟨x, rfl⟩
  have hd : Disjoint (A.map g) (A ⊓ LinearMap.ker g) :=
    hs.mono hrg inf_le_right
  have hker : A ⊓ LinearMap.ker g ≤ C ⊓ LinearMap.ker g :=
    inf_le_inf hAC le_rfl
  have hsub : A.map g ⊔ (A ⊓ LinearMap.ker g) ≤ C ⊓ LinearMap.ker f :=
    sup_le (le_inf hg hgf) (hker.trans (le_inf inf_le_left hk))
  have hdim :
      finrank k (A.map g ⊔ (A ⊓ LinearMap.ker g) : Submodule k V) =
        finrank k A := by
    calc
      _ = finrank k (A.map g) +
          finrank k (A ⊓ LinearMap.ker g : Submodule k V) := by
        have hi : A.map g ⊓ (A ⊓ LinearMap.ker g) = ⊥ :=
          disjoint_iff.mp hd
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (A.map g) (A ⊓ LinearMap.ker g)
        rw [hi] at h
        simpa using h
      _ = finrank k A := restricted_rank_nullity A g
  have hle := Submodule.finrank_mono hsub
  rw [hdim] at hle
  calc
    finrank k A + finrank k (C.map f)
        ≤ finrank k (C ⊓ LinearMap.ker f : Submodule k V) + finrank k (C.map f) :=
          Nat.add_le_add hle le_rfl
    _ = finrank k (C.map f) + finrank k (C ⊓ LinearMap.ker f : Submodule k V) :=
          Nat.add_comm _ _
    _ = finrank k C := restricted_rank_nullity C f

end RankCriteria.RankJump

end
