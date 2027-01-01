-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicEnd
public import RankCriteria.CyclicRecursion

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicLift

open Module

open CyclicData CyclicStage
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [Fintype X] [Fintype A]

/-- Lift rows of the degree-zero map through the two differentials.
The weak bound on the multi-degree suffices in every degree. -/
theorem construct (p : ℕ) (hp : 2 ≤ p) (w : A → ι → ℕ) (H : X → ι → ℕ)
    (hw : ∀ a, (∑ i, w a i) ≤ p-1) (o : A) (ho : ∀ b, w b = 0 → b = o)
    (pureRow : A → X) (hH : ∀ a i, H (pureRow a) i = p * w a i)
    (hp' : ((p-1 : ℕ) : k) ≠ 0)
    (d S : ℕ → End k (X → k)) (D : End k (Rows k ι A X))
    (hsq : ∀ F, D (D F) = 0)
    (hD : ∀ n F, supported p w H n F → supported p w H (n+1) (D F))
    (hd : ∀ n F, act (d n) (D F) = D (act (d n) F))
    (hS : ∀ n F, act (S n) (D F) = D (act (S n) F))
    (hperiod : ∀ n, S n ^ (p-1) = 1)
    (hcomm : ∀ n f, d n (S (n+1) f) = S n (d n f))
    (hstable : ∀ n f x, (∀ y, H y = H x → f y = 0) → S n f x = 0)
    (hpres : ∀ n f x, (∀ y, H y = H x → f y = 0) → d n f x = 0)
    (hrange : ∀ n b, d n b = 0 → (∀ a, b (pureRow a) = 0) →
      b ∈ LinearMap.range (d (n+1)))
    (ζ : k) (hphase : ∀ j : ℕ, 0 < j → j < p-1 → ζ^j ≠ 1)
    (heigen : ∀ n f, S n f = f → ∀ a, phase ζ n * f (pureRow a) = f (pureRow a))
    (hcorrect : ∀ a, (∑ i, w a i) = p-1 →
      ∃ C : Rows k ι A X, supported p w H (2*(p-1)-1) C ∧
        act (S (2*(p-1)-1)) C = C ∧ act (d (2*(p-1)-2)) C = 0 ∧
        (D C) (double w a) o (pureRow a) = 1 ∧
        ∀ α b a', (D C) α b (pureRow a') ≠ 0 → a' = a ∧ α = double w a ∧ b = o)
    (F₀ : Rows k ι A X) (hstart : supported p w H 0 F₀) (hinv : act (S 0) F₀ = F₀)
    (hfirst : ∀ α b, D F₀ α b ∈ LinearMap.range (d 0)) :
    ∃ F : ℕ → Rows k ι A X, F 0 = F₀ ∧
      (∀ n, supported p w H n (F n) ∧ act (S n) (F n) = F n) ∧
      ∀ n, act (d n) (F (n+1)) = D (F n) := by
  let good := fun n G => supported p w H n G ∧ act (S n) G = G
  have primitive (n : ℕ) (G : Rows k ι A X) (hG : good n G)
      (hr : ∀ α b, D G α b ∈ LinearMap.range (d n)) :
      ∃ F, good (n+1) F ∧ act (d n) F = D G := by
    obtain ⟨F,hF,hi,he⟩ := CyclicStage.lift p hp' w H d S hperiod hcomm hstable
      hpres n (D G) (hD n G hG.1) ((hS _ _).trans (congrArg D hG.2)) hr
    exact ⟨F,⟨hF,hi⟩,he⟩
  refine CyclicRecursion.sequence D (fun n => act (d n)) hsq hd good F₀ ⟨hstart,hinv⟩
    (primitive 0 F₀ ⟨hstart,hinv⟩ hfirst) ?_
  intro n G hG hz
  have changeRow : ∃ G', good (n+1) G' ∧ act (d n) G' = act (d n) G ∧
      atPure pureRow (D G') := by
    by_cases hn : 2*(p-1) ≤ n+2
    · obtain ⟨J,hJ,hi,hj,hpure⟩ := CyclicEnd.correction p hp w H hw o ho pureRow hH
        d S D hD hcorrect n hn G hG.1 hG.2
      exact ⟨J,⟨hJ,hi⟩,hj,hpure⟩
    · refine ⟨G,hG,rfl,?_⟩
      intro α b a
      have hin : act (S (n+1)) (D G) = D G := (hS _ _).trans (congrArg D hG.2)
      have hs : S (n+1) (D G α b) = D G α b := congrFun (congrFun hin α) b
      have he := heigen (n+1) _ hs a
      have hne : phase ζ (n+1) ≠ 1 := hphase _ (by omega) (by omega)
      by_contra h
      exact hne (mul_right_cancel₀ h (he.trans (one_mul _).symm))
  obtain ⟨G',hg,he,hpure⟩ := changeRow
  have hclosed : act (d n) (D G') = 0 := by
    rw [hd,he,← hd,hz]
  have hr (α b) : D G' α b ∈ LinearMap.range (d (n+1)) :=
    hrange n _ (congrFun (congrFun hclosed α) b) (hpure α b)
  obtain ⟨F,hF,he'⟩ := primitive (n+1) G' hg hr
  exact ⟨G',F,hg,hF,he,he'⟩

end RankCriteria.CyclicLift

end
