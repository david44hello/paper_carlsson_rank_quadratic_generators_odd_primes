-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpData

@[expose] public section
noncomputable section

namespace RankCriteria.SharpIsotropic

open Module

open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]

private lemma finrank_sup_line (P : Submodule k D) (v : D) (hv : v ∉ P) :
    finrank k ↥(P ⊔ Submodule.span k {v}) = finrank k P + 1 := by
  have hv0 : v ≠ 0 := by
    intro h
    apply hv
    rw [h]
    exact P.zero_mem
  have hd : Disjoint P (Submodule.span k {v}) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx'
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      apply hv
      have h := P.smul_mem a⁻¹ hx
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h
  have hline : finrank k ↥(Submodule.span k {v}) = 1 := by
    apply finrank_span_singleton
    exact hv0
  have h := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span k {v})
  rw [hd.eq_bot, hline] at h
  simpa using h

lemma coannihilator_dim (E : Submodule k (Dual k D)) :
    finrank k E + finrank k E.dualCoannihilator = finrank k D := by
  first
  | exact Submodule.finrank_add_finrank_dualCoannihilator_eq E
  | exact Subspace.finrank_add_finrank_dualCoannihilator_eq E
  | simpa [Nat.add_comm] using
      Submodule.finrank_add_finrank_dualAnnihilator_eq E.dualCoannihilator
  | simpa [Nat.add_comm] using
      Subspace.finrank_add_finrank_dualAnnihilator_eq E.dualCoannihilator

theorem subspace (E : Submodule k (Dual k D)) (u : D)
    (hu : ∃ f ∈ E, (f : Dual k D) u ≠ 0) (A : Submodule k (D →ₗ[k] Dual k D))
    (ha : ∀ B ∈ A, ∀ x, B x x = 0)
    (hr : values A u ≤ E)
    (hk : ∀ y ∈ E.dualCoannihilator, values A y ≤ E) :
    ∃ H : Submodule k D, finrank k D + 1 = finrank k H + finrank k E ∧
      ∀ B ∈ A, ∀ y ∈ H, ∀ z ∈ H, B y z = 0 := by
  let K := E.dualCoannihilator
  have hK : ∀ x ∈ K, ∀ g ∈ E, (g : Dual k D) x = 0 := by
    intro x hx
    change x ∈ E.dualCoannihilator at hx
    rw [Submodule.mem_dualCoannihilator] at hx
    first
    | exact hx
    | intro g hg
      exact hx ⟨g, hg⟩
  have huK : u ∉ K := by
    obtain ⟨f, hf, hfu⟩ := hu
    intro h
    exact hfu (hK u h f hf)
  refine ⟨K ⊔ Submodule.span k {u}, ?_, ?_⟩
  · have hdim : finrank k E + finrank k K = finrank k D :=
      coannihilator_dim E
    rw [finrank_sup_line K u huK, ← hdim]
    omega
  · intro B hB y hy z hz
    obtain ⟨y₀, hy₀, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨z₀, hz₀, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hBu : B u ∈ E := hr ⟨B, hB, rfl⟩
    have hBy : B y₀ ∈ E := hk y₀ hy₀ ⟨B, hB, rfl⟩
    have huy : B u y₀ = 0 := hK y₀ hy₀ (B u) hBu
    have huz : B u z₀ = 0 := hK z₀ hz₀ (B u) hBu
    have hyz : B y₀ z₀ = 0 := hK z₀ hz₀ (B y₀) hBy
    have hyu : B y₀ u = 0 := by
      simpa only [map_add, LinearMap.add_apply, ha B hB y₀, ha B hB u,
        huy, zero_add, add_zero] using ha B hB (y₀ + u)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hyz, hyu, huz, ha B hB u, smul_zero, add_zero]

theorem codim (E : Submodule k (Dual k D)) (u : D)
    (hu : ∃ f ∈ E, (f : Dual k D) u ≠ 0) :
    finrank k ↥(E ⊓ LinearMap.ker (Dual.eval k D u)) + 1 = finrank k E := by
  obtain ⟨f, hf, hfu⟩ := hu
  let F := E ⊓ LinearMap.ker (Dual.eval k D u)
  have hfF : f ∉ F := by
    intro h
    have hker : f ∈ LinearMap.ker (Dual.eval k D u) := h.2
    rw [LinearMap.mem_ker] at hker
    exact hfu hker
  have hsup : F ⊔ Submodule.span k {f} = E := by
    apply le_antisymm
    · apply sup_le
      · exact inf_le_left
      · intro g hg
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
        exact E.smul_mem a hf
    · intro g hg
      let a := g u / f u
      have hker : g - a • f ∈ LinearMap.ker (Dual.eval k D u) := by
        rw [LinearMap.mem_ker]
        change (g - a • f) u = 0
        rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        exact sub_eq_zero.mpr (div_mul_cancel₀ (g u) hfu).symm
      have hF : g - a • f ∈ F :=
        ⟨E.sub_mem hg (E.smul_mem a hf), hker⟩
      exact Submodule.mem_sup.mpr
        ⟨g - a • f, hF, a • f, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
          sub_add_cancel g (a • f)⟩
  have hdim := finrank_sup_line F f hfF
  rw [hsup] at hdim
  exact hdim.symm

end RankCriteria.SharpIsotropic

end
