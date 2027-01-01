-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.StringKernel
public import RankCriteria.StringQuotient
public import RankCriteria.PairIntersection
public import RankCriteria.StringUpper

@[expose] public section
noncomputable section

namespace RankCriteria.StringTheorem

open Module

open Joint StringKernel
variable {k T L : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L] [Infinite k]

private theorem witness (E : End k T) (hE : E ≠ 0) : ∃ t : T, ∃ φ : Dual k T, φ (E t) ≠ 0 := by
  by_contra! h
  apply hE
  apply LinearMap.ext
  intro t
  apply (Module.evalEquiv k T).injective
  apply LinearMap.ext
  intro φ
  change φ (E t) = φ 0
  rw [h,map_zero]

private theorem mapped (A : Submodule k (End k T)) (t : T) (φ : Dual k T) :
    A.map (ends t φ) = LinearMap.range (joint A t φ) := by
  ext w
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,a.property,rfl⟩

/-- The maximal block length is m+1. A vector and covector
detecting a string of that length test the common radical. -/
theorem bounds (X : L →ₗ[k] End k T) (hc : ∀ u v, Commute (X u) (X v))
    (A : Submodule k (L →ₗ[k] L →ₗ[k] k)) (R : Submodule k L)
    (hR : ∀ v, v ∈ R ↔ ∀ η ∈ A, ∀ u, η v u = 0)
    (p m : ℕ) (hp : ¬ p ∣ m+1) (hmax : ∀ u, X u ^ (m+1) = 0)
    (hsum : ∀ v u, (∃ η ∈ A, η v u ≠ 0) → ∀ P Q : Submodule k T, IsCompl P Q →
      P ≤ P.comap (X v) → Q ≤ Q.comap (X v) → P ≤ P.comap (X u) → Q ≤ Q.comap (X u) →
      p ∣ finrank k P)
    (hex : ∃ u, X u ^ m ≠ 0) :
    (∀ (t : T) (φ : Dual k T), (∃ u, φ ((X u ^ m) t) ≠ 0) →
      LinearMap.ker ((ends t φ).comp X) ≤ R) ∧
    finrank k (L ⧸ R) + 1 ≤ finrank k T ∧
    ∀ F : Submodule k (End k T), F ≤ LinearMap.range X → F ≠ ⊥ → F.comap X ≤ R →
      (finrank k (L ⧸ R) : ℝ) + 2 * Real.sqrt (finrank k F) ≤ finrank k T := by
  have htest := StringKernel.radical X hc A R hR p m hp hmax hsum
  obtain ⟨u,hu⟩ := hex
  obtain ⟨t,φ,h⟩ := witness (X u ^ m) hu
  have upper (z : T) (ψ : Dual k T) (hz : ψ ((X u ^ m) z) ≠ 0) :
      finrank k (LinearMap.range ((ends z ψ).comp X)) + 1 ≤ finrank k T := by
    rw [LinearMap.range_comp,mapped]
    apply StringUpper.bound
    · rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩
      exact hc x y
    · rintro ⟨_,⟨x,rfl⟩⟩
      exact ⟨m+1,hmax x⟩
    · rintro rfl
      simp at hz
  refine ⟨htest,?_,?_⟩
  · have hk := Submodule.finrank_mono (htest t φ ⟨u,h⟩)
    have hd := ((ends t φ).comp X).finrank_range_add_finrank_ker
    have hq := Submodule.finrank_quotient_add_finrank R
    have hupper := upper t φ h
    omega
  · intro F hF hn hpre
    obtain ⟨b,ψ,P,_,hp',_,hs,hgen⟩ := joint_finrank_generic_lower F hn
    obtain ⟨z,f,hz,hp''⟩ := PairIntersection.both _ t φ h b ψ P hp'
    have hi := hs.trans (hgen z f hp'')
    have hq := StringQuotient.bound X (ends z f) F hF R (htest z f ⟨u,hz⟩) hpre
    rw [mapped] at hq
    have hnat := Nat.le_trans (Nat.succ_le_succ hq) (upper z f hz)
    have hr : (finrank k (L ⧸ R) : ℝ) + finrank k (LinearMap.range (joint F z f)) + 1 ≤
        finrank k T := by exact_mod_cast hnat
    linarith only [hr,hi]

end RankCriteria.StringTheorem

end
