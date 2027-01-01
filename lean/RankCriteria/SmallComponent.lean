-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordLevel
public import RankCriteria.LayerWords

@[expose] public section
noncomputable section

namespace RankCriteria.SmallComponent

open Module

open WordLevel
variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]
variable {C ι : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C] [Fintype ι]

theorem lift (x : T) (B : L →ₗ[k] T) (π : T →ₐ[k] C)
    (hgen : Submodule.span k (Set.range fun l : List L => (l.map (π.toLinearMap.comp B)).prod) = ⊤)
    (e : C) (s : ℕ) (hs : 0 < s)
    (hd : finrank k (LinearMap.range (Algebra.lmul k C e)) ≤ s)
    (t : C) :
    ∃ v ∈ level x B s, e * π v = e * t := by
  have hprod (l : List L) :
      π (l.map B).prod = (l.map (π.toLinearMap.comp B)).prod := by
    induction l with
    | nil => simp
    | cons y l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih] <;> rfl
  have hspan :
      Submodule.span k {v | ∃ l : List L, l.length < s ∧
        v = e * (l.map (π.toLinearMap.comp B)).prod} ≤
      (level x B s).map ((Algebra.lmul k C e).comp π.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map B).prod, ?_, ?_⟩
    · unfold level
      apply Submodule.subset_span
      exact ⟨l, 0, hl.le, by rw [pow_zero, one_mul]⟩
    · change e * π (l.map B).prod = e * (l.map (π.toLinearMap.comp B)).prod
      rw [hprod]
  have ht : e * t ∈ LinearMap.range (Algebra.lmul k C e) := ⟨t, rfl⟩
  obtain ⟨v, hv, heq⟩ :=
    hspan (LayerWords.full (π.toLinearMap.comp B) e hgen s hs hd ht)
  exact ⟨v, hv, heq⟩

end RankCriteria.SmallComponent

end
