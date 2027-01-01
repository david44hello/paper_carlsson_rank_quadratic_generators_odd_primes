-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.TraceWord

@[expose] public section
noncomputable section

namespace RankCriteria.Survival

open Module

open TraceWord
variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}

private theorem commute (g : ι → End k V) (hc : ∀ a b, Commute (g a) (g b))
    (a : ι) (l : List ι) : Commute (g a) (operator g l) := by
  induction l with
  | nil => simpa [operator] using Commute.one_right (g a)
  | cons b l ih =>
    change Commute (g a) ((g b - 1) * operator g l)
    exact ((hc a b).sub_right (Commute.one_right _)).mul_right ih

theorem inputs (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : ι → End k V) (G : ι → End k W)
    (hc : ∀ a b, Commute (g a) (g b))
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (U : Fin s → Set V) (hs : ∀ i x, x ∈ U i → ∀ a, g a x ∈ U i)
    (l : List ι) (w : Fin s → List ι) (v : Fin s → V) (hv : ∀ i, v i ∈ U i)
    (hn : operator G l (M (fun i => operator g (w i) (v i))) ≠ 0) :
    ∃ (t : Fin s → List ι) (u : Fin s → V), (∀ i, u i ∈ U i) ∧
      M (fun i => operator g (t i) (u i)) ≠ 0 ∧
      ∀ c, (∑ i, cost c (t i)) = (∑ i, cost c (w i)) + cost c l := by
  let F := fun i r => (operator g r) '' (U i)
  have h₁ : ∀ i r x, x ∈ F i r → ∀ a, g a x ∈ F i r := by
    rintro i r _ ⟨z,hz,rfl⟩ a
    exact ⟨g a z,hs i z hz a,DFunLike.congr_fun (commute g hc a r).eq.symm z⟩
  have h₂ : ∀ i r x, x ∈ F i r → ∀ a, g a x - x ∈ F i (a :: r) := by
    rintro i r _ ⟨z,hz,rfl⟩ a
    exact ⟨z,hz,rfl⟩
  obtain ⟨t,y,hY,hy,ht⟩ := distribute M g G he F h₁ h₂ l w _
    (fun i => ⟨v i,hv i,rfl⟩) hn
  change ∀ i, ∃ x ∈ U i, operator g (t i) x = y i at hy
  choose u hu hy' using hy
  refine ⟨t,u,hu,?_,ht⟩
  simpa only [funext hy'] using hY

theorem total (q : ι → Bool) (t : List ι) :
    cost (outside q) t + cost (inside q) t = t.length := by
  induction t with
  | nil => simp [cost]
  | cons a t ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons, inside, outside] at *
    split <;> omega

end RankCriteria.Survival

end
