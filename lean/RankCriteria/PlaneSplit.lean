-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Planes

@[expose] public section
noncomputable section

namespace RankCriteria.PlaneSplit

open Module

open Planes
variable {k X Y V W : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k V] [FiniteDimensional k W]

private lemma mem_plane (F : X →ₗ[k] Y →ₗ[k] V) (x : X) (y : Y) :
    F x y ∈ plane F := by
  unfold plane
  exact Submodule.subset_span ⟨x, y, rfl⟩

private lemma plane_le (F : X →ₗ[k] Y →ₗ[k] V) (P : Submodule k V)
    (h : ∀ x y, F x y ∈ P) : plane F ≤ P := by
  unfold plane
  apply Submodule.span_le.mpr
  rintro _ ⟨x, y, rfl⟩
  exact h x y

private lemma width_le_prod (F : X →ₗ[k] Y →ₗ[k] V) :
    width F ≤ finrank k X * finrank k Y := by
  have h : plane F ≤ LinearMap.range (TensorProduct.lift F) := by
    apply plane_le
    intro x y
    exact ⟨TensorProduct.tmul k x y, by simp⟩
  calc
    width F ≤ finrank k (LinearMap.range (TensorProduct.lift F)) :=
      Submodule.finrank_mono h
    _ ≤ finrank k (TensorProduct k X Y) :=
      LinearMap.finrank_range_le _
    _ = finrank k X * finrank k Y := by
      rw [Module.finrank_tensorProduct]

private lemma compl_finrank {U U' : Submodule k X} (h : IsCompl U U') :
    finrank k U' = finrank k X - finrank k U := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq U U'
  rw [h.sup_eq_top, h.inf_eq_bot] at he
  simp at he
  omega

private lemma compl_decompose {U U' : Submodule k X} (h : IsCompl U U')
    (x : X) : ∃ u : U, ∃ u' : U', (u : X) + (u' : X) = x := by
  have hx : x ∈ U ⊔ U' := by
    rw [h.sup_eq_top]
    simp
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩

private lemma sup_finrank_le (A B : Submodule k V) :
    finrank k ↥(A ⊔ B) ≤ finrank k A + finrank k B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

theorem sum (F : X →ₗ[k] Y →ₗ[k] V) (U : Submodule k X) (K : Submodule k Y) :
    width F ≤ width (F.domRestrict U) + width (F.flip.domRestrict K) +
      (finrank k X - finrank k U) * (finrank k Y - finrank k K) := by
  obtain ⟨U', hU⟩ := Submodule.exists_isCompl U
  obtain ⟨K', hK⟩ := Submodule.exists_isCompl K
  let A := plane (F.domRestrict U)
  let B := plane (F.flip.domRestrict K)
  let G : U' →ₗ[k] K' →ₗ[k] V :=
    ((F.domRestrict U').flip.domRestrict K').flip
  have hsub : plane F ≤ (A ⊔ B) ⊔ plane G := by
    apply plane_le
    intro x y
    obtain ⟨u, u', rfl⟩ := compl_decompose hU x
    obtain ⟨v, v', rfl⟩ := compl_decompose hK y
    rw [map_add F, LinearMap.add_apply, map_add (F (u' : X)), ← add_assoc]
    have ha : F (u : X) ((v : Y) + (v' : Y)) ∈ A :=
      mem_plane (F.domRestrict U) u ((v : Y) + (v' : Y))
    have hb : F (u' : X) (v : Y) ∈ B :=
      mem_plane (F.flip.domRestrict K) v (u' : X)
    have hc : F (u' : X) (v' : Y) ∈ plane G :=
      mem_plane G u' v'
    exact Submodule.mem_sup.mpr
      ⟨_, Submodule.mem_sup.mpr ⟨_, ha, _, hb, rfl⟩, _, hc, rfl⟩
  rw [← compl_finrank hU, ← compl_finrank hK]
  exact (Submodule.finrank_mono hsub).trans
    ((sup_finrank_le (A ⊔ B) (plane G)).trans
      (Nat.add_le_add (sup_finrank_le A B) (width_le_prod G)))

end RankCriteria.PlaneSplit

end
