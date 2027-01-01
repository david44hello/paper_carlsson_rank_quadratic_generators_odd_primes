-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.ChangeSlot

@[expose] public section
noncomputable section

namespace RankCriteria.TraceWord

open Module

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}

private lemma single (w : Fin s → List ι) (i : Fin s) (a : ι) (c : ι → ℕ) :
    ∑ j, cost c (Function.update w i (a :: w i) j) = (∑ j, cost c (w j)) + c a := by
  calc
    _ = ∑ j, (cost c (w j) + if j = i then c a else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases h : j = i
      · subst j
        simp [cost, add_comm]
      · simp [h]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Move each difference to one slot. The inputs at the other positions
may be translated. This form avoids spending a difference more than once. -/
theorem distribute (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : ι → End k V) (G : ι → End k W) (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (F : Fin s → List ι → Set V)
    (hs : ∀ i u x, x ∈ F i u → ∀ a, g a x ∈ F i u)
    (hd : ∀ i u x, x ∈ F i u → ∀ a, g a x - x ∈ F i (a :: u))
    (l : List ι) (w : Fin s → List ι) (v : Fin s → V) (hm : ∀ i, v i ∈ F i (w i))
    (hne : operator G l (M v) ≠ 0) :
    ∃ (t : Fin s → List ι) (y : Fin s → V), M y ≠ 0 ∧ (∀ i, y i ∈ F i (t i)) ∧
      ∀ c, (∑ i, cost c (t i)) = (∑ i, cost c (w i)) + cost c l := by
  induction l using List.reverseRecOn generalizing w v with
  | nil => exact ⟨w,v,by simpa [operator] using hne,hm,fun c => by simp [cost]⟩
  | append_singleton l a ih =>
    have hstep : (operator G l).compMultilinearMap M (fun i => g a (v i)) ≠
        (operator G l).compMultilinearMap M v := by
      change operator G l (M _) ≠ operator G l (M _)
      rw [← he, ← sub_ne_zero, ← map_sub]
      simpa [operator, Module.End.mul_apply] using hne
    obtain ⟨i,z,hz,hn⟩ := ChangeSlot.change _ _ _ hstep
    have hw : ∀ j, Function.update z i (g a (v i) - v i) j ∈
        F j (Function.update w i (a :: w i) j) := by
      intro j
      by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using hd i _ _ (hm i) a
      rw [Function.update_of_ne h, Function.update_of_ne h]
      rcases hz j with hj | hj
      · rw [hj]
        exact hs j _ _ (hm j) a
      · rw [hj]
        exact hm j
    obtain ⟨t,y,ht,hy,hc⟩ := ih _ _ hw hn
    refine ⟨t,y,ht,hy,?_⟩
    intro c
    rw [hc, single]
    simp [cost, add_assoc, add_comm, add_left_comm]

end RankCriteria.TraceWord

end
