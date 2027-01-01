-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Flag

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {k D W G : Type*} [Field k]
variable [AddCommGroup D] [Module k D]
variable [AddCommGroup W] [Module k W]
variable [AddCommGroup G] [Module k G]

variable (B : D →ₗ[k] W →ₗ[k] G)

variable [FiniteDimensional k D] [FiniteDimensional k G]

omit [FiniteDimensional k G] in
private theorem rank_on (f : D →ₗ[k] G) (P : Submodule k D) :
    Module.finrank k (P.map f) +
        Module.finrank k (P ⊓ LinearMap.ker f : Submodule k D) =
      Module.finrank k P := by
  let g : P →ₗ[k] G := f.comp P.subtype
  have hr : LinearMap.range g = P.map f := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let e : LinearMap.ker g ≃ₗ[k] ↥(P ⊓ LinearMap.ker f : Submodule k D) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hr, e.finrank_eq] at h
  exact h

theorem step (H : Submodule k D) (S : Submodule k G) (w : W)
    (outside : ¬ H.map (B.flip w) ≤ S) :
    cut B H S w < H ∧
    S < grow B H S w ∧
    Module.finrank k (cut B H S w) + Module.finrank k (grow B H S w) =
      Module.finrank k H + Module.finrank k S := by
  constructor
  · unfold cut
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    exact outside (Submodule.map_le_iff_le_comap.mpr (h.trans inf_le_right))
  constructor
  · unfold grow
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    exact outside (le_sup_right.trans h)
  · have hk : LinearMap.ker (B.flip w) ≤ S.comap (B.flip w) := by
      intro x hx
      change (B.flip w) x ∈ S
      rw [LinearMap.mem_ker.mp hx]
      exact S.zero_mem
    have hker :
        cut B H S w ⊓ LinearMap.ker (B.flip w) =
          H ⊓ LinearMap.ker (B.flip w) := by
      unfold cut
      rw [inf_assoc, inf_eq_right.mpr hk]
    have him :
        (cut B H S w).map (B.flip w) = S ⊓ H.map (B.flip w) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx.2, x, hx.1, rfl⟩
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hH := rank_on (B.flip w) H
    have hcut := rank_on (B.flip w) (cut B H S w)
    rw [him, hker] at hcut
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S (H.map (B.flip w))
    unfold grow
    omega

theorem finish (H : Submodule k D) (S : Submodule k G) :
    ∃ (ws : List W) (K : Submodule k D) (T : Submodule k G),
      Steps B H S ws K T ∧
      ws.length ≤ Module.finrank k H ∧
      Module.finrank k K + Module.finrank k T =
        Module.finrank k H + Module.finrank k S ∧
      ∀ w : W, K.map (B.flip w) ≤ T := by
  classical
  generalize hn : Module.finrank k H = n
  induction n using Nat.strong_induction_on generalizing H S with
  | ind n ih =>
    by_cases hall : ∀ w : W, H.map (B.flip w) ≤ S
    · refine ⟨[], H, S, Steps.nil H S, Nat.zero_le _, ?_, hall⟩
      rw [hn]
    · obtain ⟨w, hw⟩ := not_forall.mp hall
      obtain ⟨hd, hi, hb⟩ := step B H S w hw
      have hlt := Submodule.finrank_lt_finrank_of_lt hd
      have hlt' : Module.finrank k (cut B H S w) < n := by
        omega
      obtain ⟨ws, K, T, ht, hl, he, hfinal⟩ :=
        ih _ hlt' (cut B H S w) (grow B H S w) rfl
      refine ⟨w :: ws, K, T, Steps.cons w hw hd hi hb ht, ?_, ?_, hfinal⟩
      · rw [List.length_cons]
        omega
      · omega

theorem select :
    ∃ (ws : List W) (K : Submodule k D) (T : Submodule k G),
      Steps B ⊤ ⊥ ws K T ∧
      ws.length ≤ Module.finrank k D ∧
      Module.finrank k K + Module.finrank k T = Module.finrank k D ∧
      ∀ x : D, x ∈ K → ∀ w : W, B x w ∈ T := by
  obtain ⟨ws, K, T, hsteps, hlen, hdim, hall⟩ := finish B ⊤ ⊥
  refine ⟨ws, K, T, hsteps, ?_, ?_, ?_⟩
  · simpa using hlen
  · simpa using hdim
  · intro x hx w
    apply hall w
    exact ⟨x, hx, rfl⟩

end RankCriteria.Flag

end
end
