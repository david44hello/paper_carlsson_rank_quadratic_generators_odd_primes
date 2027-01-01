-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpForms
public import RankCriteria.SharpIsotropic

@[expose] public section
noncomputable section

namespace RankCriteria.SharpDimension

open Module

open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]

theorem support (A : Submodule k (D →ₗ[k] Dual k D)) (ha : ∀ B ∈ A, ∀ x, B x x = 0) :
    dimension A = finrank k ↥(⨆ x, values A x) := by
  let E := ⨆ x, values A x
  have he : E.dualCoannihilator = radical A := by
    ext z
    constructor
    · intro hz B hB
      apply LinearMap.ext
      intro y
      have hm : B y ∈ E := Submodule.mem_iSup_of_mem y ⟨B,hB,rfl⟩
      rw [SharpForms.skew B (ha _ hB),SharpForms.kills hz hm,neg_zero]
      rfl
    · intro hz
      have hle : E ≤ LinearMap.ker (Dual.eval k D z) := by
        apply iSup_le
        rintro y _ ⟨B,hB,rfl⟩
        change B y z = 0
        rw [SharpForms.skew B (ha _ hB),show B z = 0 from hz B hB,LinearMap.zero_apply,neg_zero]
      change E.subtype.flip z = 0
      exact LinearMap.ext fun f => hle f.property
  have hd := SharpIsotropic.coannihilator_dim E
  rw [he] at hd
  change finrank k D - finrank k (radical A) = finrank k E
  omega

end RankCriteria.SharpDimension

end
