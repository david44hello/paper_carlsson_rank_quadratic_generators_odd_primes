-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.CyclicData
public import RankCriteria.CyclicAverage
public import RankCriteria.CyclicExtension

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicStage

open Module

open CyclicData
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [Fintype X]

theorem lift (p : ℕ) (hp : ((p-1 : ℕ) : k) ≠ 0)
    (w : A → ι → ℕ) (H : X → ι → ℕ)
    (d S : ℕ → End k (X → k))
    (hperiod : ∀ n, S n ^ (p-1) = 1)
    (hcomm : ∀ n f, d n (S (n+1) f) = S n (d n f))
    (hstable : ∀ n f x, (∀ y, H y = H x → f y = 0) → S n f x = 0)
    (hpres : ∀ n f x, (∀ y, H y = H x → f y = 0) → d n f x = 0)
    (n : ℕ) (F : Rows k ι A X) (hs : supported p w H (n+1) F)
    (hinv : act (S n) F = F)
    (hF : ∀ α b, F α b ∈ LinearMap.range (d n)) :
    ∃ G, supported p w H (n+1) G ∧ act (S (n+1)) G = G ∧ act (d n) G = F := by
  have hl (α : ι → ℕ) (b : A) :
      ∃ g : X → k, (∀ x, g x ≠ 0 → (∑ i, α i) = n+1 ∧
        ∀ i, expense p (α i) + w b i ≤ H x i) ∧ S (n+1) g = g ∧ d n g = F α b := by
    let P := fun t : ι → ℕ => (∑ i, α i) = n+1 ∧
      ∀ i, expense p (α i) + w b i ≤ t i
    obtain ⟨z,hz,hgood⟩ := CyclicExtension.extend H (d n) (hpres n) P (F α b)
      (hs α b) (hF α b)
    have hsub : ∀ z ∈ allowed k H P, S (n+1) z ∈ allowed k H P := by
      intro z hz x hx
      by_contra hbad
      apply hx
      apply hstable
      intro y hy
      by_contra hne
      exact hbad (hy ▸ (show P (H y) from hz y hne))
    have hi : S n (F α b) = F α b := congrFun (congrFun hinv α) b
    exact CyclicAverage.primitive _ hp _ _ (hperiod (n+1)) (d n) (hcomm n)
      _ hsub _ hi ⟨z,hgood,hz⟩
  choose G hG hI hd using hl
  exact ⟨G,hG,funext fun α => funext (hI α),funext fun α => funext (hd α)⟩

end RankCriteria.CyclicStage

end
