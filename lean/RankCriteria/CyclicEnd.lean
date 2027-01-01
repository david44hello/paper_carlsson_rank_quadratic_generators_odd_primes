-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicStage
public import RankCriteria.CyclicCost

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicEnd

open Module

open CyclicData CyclicStage
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [Fintype A]

private theorem sub_supported (p : ℕ) (w : A → ι → ℕ) (H : X → ι → ℕ) (n : ℕ) (F G : Rows k ι A X)
    (hF : supported p w H n F) (hG : supported p w H n G) (c : k) :
    supported p w H n (F - c • G) := by
  intro α b x hx
  by_cases hf : F α b x = 0
  · apply hG α b x
    intro hg
    exact hx (by simp [hf,hg])
  · exact hF α b x hf

theorem correction (p : ℕ) (hp : 2 ≤ p) (w : A → ι → ℕ) (H : X → ι → ℕ)
    (hw : ∀ a, (∑ i, w a i) ≤ p-1) (o : A) (ho : ∀ b, w b = 0 → b = o)
    (pureRow : A → X) (hH : ∀ a i, H (pureRow a) i = p * w a i)
    (d S : ℕ → End k (X → k)) (D : End k (Rows k ι A X))
    (hD : ∀ n F, supported p w H n F → supported p w H (n+1) (D F))
    (hcorrect : ∀ a, (∑ i, w a i) = p-1 →
      ∃ C : Rows k ι A X, supported p w H (2*(p-1)-1) C ∧
        act (S (2*(p-1)-1)) C = C ∧ act (d (2*(p-1)-2)) C = 0 ∧
        (D C) (double w a) o (pureRow a) = 1 ∧
        ∀ α b a', (D C) α b (pureRow a') ≠ 0 → a' = a ∧ α = double w a ∧ b = o)
    (n : ℕ) (hn : 2*(p-1) ≤ n+2)
    (F : Rows k ι A X) (hF : supported p w H (n+1) F) (hS : act (S (n+1)) F = F) :
    ∃ G, supported p w H (n+1) G ∧ act (S (n+1)) G = G ∧
      act (d n) G = act (d n) F ∧ atPure pureRow (D G) := by
  classical
  have claim (s : Finset A) :
      ∃ G, supported p w H (n+1) G ∧ act (S (n+1)) G = G ∧
        act (d n) G = act (d n) F ∧ ∀ α b, ∀ a ∈ s, D G α b (pureRow a) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨F,hF,hS,rfl,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨G,hG,hI,hd,hz⟩ := ih
      by_cases hno : ∀ α b, D G α b (pureRow a) = 0
      · exact ⟨G,hG,hI,hd,by simpa [Finset.forall_mem_insert] using
          (show ∀ α b, D G α b (pureRow a) = 0 ∧ ∀ a ∈ s, D G α b (pureRow a) = 0 from
            fun α b => ⟨hno α b,hz α b⟩)⟩
      have extreme (α b) (hne : D G α b (pureRow a) ≠ 0) :
          n+2 = 2*(p-1) ∧ (∑ i, w a i) = p-1 ∧ α = double w a ∧ b = o := by
        obtain ⟨hr,hl⟩ := hD _ _ hG α b _ hne
        obtain ⟨h1,h2,h3,h4⟩ := CyclicCost.extreme p hp (w a) (w b) α (hw a)
          (hn.trans hr.ge) (fun i => (hl i).trans_eq (hH a i))
        exact ⟨hr.symm.trans h1,h2,funext h3,ho b h4⟩
      push Not at hno
      obtain ⟨α,b,hne⟩ := hno
      obtain ⟨hr,hwt,_⟩ := extreme α b hne
      obtain ⟨C,hC,hi,hker,hunit,hrest⟩ := hcorrect a hwt
      rw [show 2*(p-1)-1 = n+1 by omega] at hC hi
      rw [show 2*(p-1)-2 = n by omega] at hker
      let c := D G (double w a) o (pureRow a)
      refine ⟨G - c • C, sub_supported _ _ _ _ _ _ hG hC c, ?_, ?_, ?_⟩
      · rw [map_sub,map_smul,hI,hi]
      · rw [map_sub,map_smul,hker,smul_zero,sub_zero,hd]
      · intro β b' a' ha'
        rw [map_sub,map_smul]
        change D G β b' (pureRow a') - c * D C β b' (pureRow a') = 0
        rcases Finset.mem_insert.mp ha' with rfl|hs
        · by_cases hit : β = double w a' ∧ b' = o
          · obtain ⟨hβ,hb⟩ := hit
            subst β b'
            simp [c,hunit]
          · have h1 : D G β b' (pureRow a') = 0 :=
              Classical.byContradiction fun h => hit (extreme β b' h).2.2
            have h2 : D C β b' (pureRow a') = 0 :=
              Classical.byContradiction fun h => hit (hrest _ _ _ h).2
            rw [h1,h2,mul_zero,sub_zero]
        · have h2 : D C β b' (pureRow a') = 0 := by
            by_contra h
            exact ha ((hrest _ _ _ h).1 ▸ hs)
          rw [hz _ _ _ hs,h2,mul_zero,sub_zero]
  obtain ⟨G,hG,hI,hd,hz⟩ := claim Finset.univ
  exact ⟨G,hG,hI,hd,fun α b a => hz α b a (Finset.mem_univ _)⟩

end RankCriteria.CyclicEnd

end
