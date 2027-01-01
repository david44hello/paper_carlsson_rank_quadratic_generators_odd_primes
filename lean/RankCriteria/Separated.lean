-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SplitSeparation
public import RankCriteria.SplitImage
public import RankCriteria.SplitStep
public import RankCriteria.ScaleJump

@[expose] public section
noncomputable section

namespace RankCriteria.Separated

open Module

variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]

/-- A common filtration and separated idempotents control the sum of
all component ranks, independently of the number of components. -/
theorem bound (F : ℕ → Submodule k T) (hm : Monotone F)
    (hmul : ∀ i j, ∀ u ∈ F i, ∀ v ∈ F j, u*v ∈ F (i+j))
    (x : T) (hx : IsNilpotent x) (hs : ∀ i, ∀ v ∈ F i, x*v ∈ F i)
    (i j : ℕ) (hij : j+3 ≤ i)
    (e : ι → T) (he : ∀ i, e i * e i = e i) (hd : ∀ i j, i ≠ j → e i * e j = 0)
    (hproj : ∀ u : T, ∃ v ∈ F (2*2^j), ∀ b, e b * v = e b * u)
    (g u z : T) (hgs : g ∈ F (2*2^j)) (hg : ∀ b, e b * g = e b * (x*z))
    (hrest : ∃ w, (1 - ∑ b, e b) * (u*g - 1) = x*w)
    (f : T →ₗ[k] W) (hf : F (2^i) ≤ LinearMap.ker f)
    (hr : ∀ b, 2^i+1 ≤ finrank k (LinearMap.range (f.comp (Algebra.lmul k T (e b))))) :
    Fintype.card ι * (2^i)^2 ≤ 8 * 2^j * (finrank k (F (2^i)) - finrank k (F (2^i / 2))) := by
  obtain ⟨a,ha,b,hg',hu⟩ := SplitSeparation.correct (F (2*2^j)) x hx (hs _) e he hd
    hproj g u z hgs hg hrest
  have hrank := SplitImage.rank (F (2*2^j)) e he hd hproj f _ hr
  have heq : (2:ℕ)^i = 8 * 2^j * 2^(i-(j+3)) := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_add, ← pow_add]
    congr 1
    omega
  apply ScaleJump.single _ _ _ _ (by positivity) (by positivity) heq
    (fun t => finrank k (F t)) (fun _ _ h => Submodule.finrank_mono (hm h))
  intro l hl hl'
  have h1 : ∀ t ∈ F (2*2^j), ∀ v ∈ F (l-2*2^j), t*v ∈ F l :=
    fun t ht v hv => hm (show 2*2^j+(l-2*2^j) ≤ l by omega) (hmul _ _ t ht v hv)
  have h2 : ∀ t ∈ F (2*2^j), ∀ v ∈ F l, t*v ∈ F (2^i) :=
    fun t ht v hv => hm (show 2*2^j+l ≤ 2^i by omega) (hmul _ _ t ht v hv)
  have hstep := SplitStep.step _ _ _ _ (hm (Nat.sub_le l (2*2^j))) (hm hl)
    h1 h2 e he hd hproj a b hg' hu ha f hf
  exact (Nat.add_le_add_left hrank _).trans hstep

end RankCriteria.Separated

end
