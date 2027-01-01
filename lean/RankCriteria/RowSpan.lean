-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.RowSpan

open Module

variable {k G W : Type*} [Field k] [AddCommGroup G] [Module k G]
    [AddCommGroup W] [Module k W] {r : ℕ}

/-- The sum of the images is spanned by the images of the chosen rows. -/
theorem images (f : Fin r → G →ₗ[k] W) (S : Submodule k G) (y : Fin r → G)
    (h : S = Submodule.span k (Set.range y)) :
    (⨆ a, S.map (f a)) = Submodule.span k
      (Set.range fun t : Fin r × Fin r => f t.1 (y t.2)) := by
  subst S
  simp_rw [Submodule.map_span]
  refine le_antisymm (iSup_le fun a => Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨b,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨(a,b),rfl⟩
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    apply Submodule.mem_iSup_of_mem a
    exact Submodule.subset_span ⟨y b,⟨b,rfl⟩,rfl⟩

end RankCriteria.RowSpan

end
