-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordLevel
public import RankCriteria.LocalIndex
public import RankCriteria.LocalUnit
public import RankCriteria.SmallComponent
public import RankCriteria.CoordinateChoice
public import RankCriteria.OrthogonalLift
public import RankCriteria.LiftNilpotent
public import RankCriteria.ScalePower

@[expose] public section
noncomputable section

namespace RankCriteria.LocalProjection

open Module

open WordLevel
variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]
variable {C ι : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C] [Fintype ι]
variable [FiniteDimensional k L]
variable {β : Type*} [Fintype β]

theorem project (x : T) (B : L →ₗ[k] T) (π : T →ₐ[k] C)
    (hgen : Submodule.span k (Set.range fun l : List L => (l.map (π.toLinearMap.comp B)).prod) = ⊤)
    (hx : IsNilpotent x) (hk : ∀ y : T, π y = 0 → ∃ z, y = x*z)
    (e : ι → T) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (ε : ι → C →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (π (e i) * t))
    (s : ℕ) (hs : 0 < s) (l : β → ι)
    (hli : LinearIndependent k (fun b => ((ε (l b)).comp π).toLinearMap.comp B))
    (hd : ∀ b, finrank k (LinearMap.range (Algebra.lmul k C (π (e (l b))))) ≤ s) :
    ∀ t : T, ∃ v ∈ level x B (2*s), ∀ i, e (l i) * v = e (l i) * t := by
  classical
  obtain ⟨y,hy⟩ := CoordinateChoice.separate _ hli
  have hδ (i j : β) : ε (l i) (π (B (y j))) = if i = j then 1 else 0 := hy i j
  have hl : Function.Injective l := fun i j h =>
    hli.injective (congrArg (fun c => ((ε c).comp π).toLinearMap.comp B) h)
  have he' (i : ι) : π (e i) * π (e i) = π (e i) := by rw [← map_mul,he]
  refine LiftNilpotent.lift π x hx hk _ ((filtered x B).2.2.2.1 _)
    (fun i => e (l i)) (fun i => he _) (fun i j h => ho _ _ (fun h' => h (hl h'))) ?_
  have hu (i : β) : ∃ u ∈ level x B s, ∃ b, π (e (l i)) * (π u * b - 1) = 0 ∧
      ∀ j, j ≠ i → π (e (l j)) * π u = 0 := by
    have hpow := ScalePower.power x B 1 s (B (y i)) ((filtered x B).2.2.1 _)
    rw [one_mul] at hpow
    have hi : ε (l i) (π ((B (y i))^s)) ≠ 0 := by simp [map_pow,hδ]
    obtain ⟨b,hb⟩ := LocalUnit.inverse _ _ (he' (l i)) (hn (l i)) _ hi
    refine ⟨_,hpow,b,hb,?_⟩
    intro j hj
    rw [map_pow]
    apply LocalIndex.vanish k C _ _ (he' _) _ s hs (hd j)
    exact hn _ _ (by rw [hδ,if_neg hj])
  have hh := OrthogonalLift.combine x B π (fun i => π (e (l i))) s
    (fun i => SmallComponent.lift x B π hgen _ s hs (hd i)) hu
  intro t
  obtain ⟨v,hv,h⟩ := hh (π t)
  exact ⟨v,hv,fun i => by rw [map_mul,map_mul]; exact h i⟩

end RankCriteria.LocalProjection

end
