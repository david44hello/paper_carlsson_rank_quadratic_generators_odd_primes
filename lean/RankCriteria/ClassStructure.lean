-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.ScalarClasses
public import RankCriteria.PeriodicNorm
public import RankCriteria.FilteredProduct

@[expose] public section
noncomputable section

namespace RankCriteria.ClassStructure

open Module

open ScalarClasses
variable {p : ℕ} [Fact p.Prime] {R C k ι : Type*}
    [CommRing R] [Algebra (ZMod p) R] [AddCommGroup C] [Module (ZMod p) C]
    [Module R C] [IsScalarTower (ZMod p) R C] [Field k] [Algebra (ZMod p) k] [Fintype ι] [CharP R p]
variable {V A U : Type*} [Ring V] [Algebra k V] [Ring A] [Algebra k A]
    [AddCommGroup U] [Module k U]

theorem laws (J : Ideal R) (y : ι → J) (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (bd : End R C) (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (inc : A →ₐ[k] V)
    (B : (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k))
    (hB : ∀ f g i c, B f g ((1 + (y i).val) • c) =
      B (f.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p)))
        (g.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p))) c)
    (hprodB : ∀ f g, (∀ c, f (bd c) = 0) → (∀ c, g (bd c) = 0) →
      (∀ c, B f g (bd c) = 0) ∧ q (B f g) = q f * q g) :
    Monotone (level J bd q inc) ∧
    ∀ a b : ℕ, ∀ x ∈ level J bd q inc a, ∀ v ∈ level J bd q inc b, x*v ∈ level J bd q inc (a+b) := by
  constructor
  · rintro a b h x ⟨u,⟨hu,hw⟩,he⟩
    exact ⟨u,⟨hu,fun r hr => hw r (Ideal.pow_le_pow_right (by omega : a+1 ≤ b+1) hr)⟩,he⟩
  · rintro a b x ⟨f,⟨hf,hfw⟩,hef⟩ v ⟨g,⟨hg,hgw⟩,heg⟩
    obtain ⟨hc,he⟩ := hprodB f g hf hg
    refine ⟨B f g,⟨hc,FilteredProduct.product J y hy B hB f g a b hfw hgw⟩,?_⟩
    change q (B f g) = inc (x*v)
    rw [he,hef,heg,map_mul]
    rfl

theorem transfer (J : Ideal R) (y : ι → J) (bd : End R C)
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V) (inc : A →ₐ[k] V)
    (T : A →ₗ[k] U) (Q : (C → k) →ₗ[k] U)
    (htr : ∀ x (w : C →ₗ[ZMod p] k), (∀ c, w (bd c) = 0) → q w = inc x →
      T x = Q (fun c => w ((∏ i, ∑ j ∈ Finset.range p, (1 + (y i).val)^j) • c))) :
    ∀ j < Fintype.card ι * (p-1), level J bd q inc j ≤ LinearMap.ker T := by
  rintro j hj x ⟨w,⟨hw,hwj⟩,he⟩
  rw [LinearMap.mem_ker,htr x w hw he]
  have hn := (PeriodicNorm.formula p J y).2
  have hz := hwj _ (Ideal.pow_le_pow_right (show j+1 ≤ Fintype.card ι * (p-1) from hj) hn)
  exact (congrArg Q (funext hz)).trans (map_zero Q)

end RankCriteria.ClassStructure

end
