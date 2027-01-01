-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.CyclicEnd
public import RankCriteria.KoszulSigns
public import RankCriteria.KoszulSpike

@[expose] public section
noncomputable section

namespace RankCriteria.EndpointBasis

open Module

open CyclicData CyclicStage KoszulRows KoszulSpike
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [LinearOrder ι]

private theorem spike_act (g : End k (X → k)) (b : A) (x : X)
    (β : ι → ℕ) :
    act g (spike β (-pulse k b x)) =
      spike β (fun c => g ((-pulse k b x) c)) := by
  classical
  funext α c
  change g (spike β (-pulse k b x) α c) = _
  by_cases h : α = β <;> simp [spike,h]

theorem correct (p : ℕ) (hp : 2 ≤ p) (w : A → ι → ℕ) (H : X → ι → ℕ)
    (pureRow : A → X) (hpur : Function.Injective pureRow) (hH : ∀ a i, H (pureRow a) i = p * w a i)
    (o : A) (top : ι → A)
    (htop : ∀ b, (∑ i, w b i) = p-1 → ∀ i j, w (top i) j = if j = i then p-1 else 0)
    (d S : ℕ → End k (X → k)) (L : ι → End k (A → X → k))
    (hd : ∀ a, d (2*(p-1)-2) (atom k (pureRow a)) = 0)
    (hS : ∀ a, S (2*(p-1)-1) (atom k (pureRow a)) = atom k (pureRow a))
    (hfree : ∀ a, (∑ i, w a i) = p-1 → ∀ i j, j ≠ i → L j (pulse k (top i) (pureRow a)) = 0)
    (hnorm : ∀ a, (∑ i, w a i) = p-1 → ∀ i,
      (L i ^ (p-1)) (pulse k (top i) (pureRow a)) = -pulse k o (pureRow a)) :
    ∀ a, (∑ i, w a i) = p-1 →
      ∃ C : Rows k ι A X, supported p w H (2*(p-1)-1) C ∧
        act (S (2*(p-1)-1)) C = C ∧ act (d (2*(p-1)-2)) C = 0 ∧
        (delta p L C) (double w a) o (pureRow a) = 1 ∧
        ∀ α b a', (delta p L C) α b (pureRow a') ≠ 0 → a' = a ∧ α = double w a ∧ b = o := by
  classical
  intro a ha
  obtain ⟨i,hi⟩ : ∃ i, 0 < w a i := by
    by_contra! hn
    have h := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => Nat.eq_zero_of_le_zero (hn i))
    omega
  let α := double w a
  let β := down α i
  let x := pureRow a
  let v := pulse k (top i) x
  have heven (j : ι) : Even (α j) := ⟨w a j, two_mul _⟩
  have hα : 0 < α i := by change 0 < 2 * w a i; omega
  have hδ : delta p L (spike β (-v)) = spike α (pulse k o x) := by
    rw [KoszulSpike.hit p L hp α heven i hα (-v)
      (fun j hj => by rw [map_neg,hfree a ha i j hj,neg_zero])]
    rw [map_neg,hnorm a ha i,neg_neg]
  refine ⟨spike β (-v), ?_, ?_, ?_, ?_, ?_⟩
  · intro γ b t hne
    have h1 : γ = β := by
      by_contra h
      exact hne (by simp [spike,h])
    subst γ
    have h2 : b = top i := by
      by_contra h
      exact hne (by simp [spike,v,pulse,h])
    subst b
    have h3 : t = x := by
      by_contra h
      exact hne (by simp [spike,v,pulse,atom,h])
    subst t
    constructor
    · have hs : (∑ j, α j) = 2*(p-1) := by simp [α,double,← Finset.mul_sum,ha]
      have := KoszulSigns.decrease α i hα
      unfold β
      omega
    · intro j
      rw [htop a ha,hH]
      by_cases hij : j = i
      · subst j
        simp only [β,down,α,double,if_true]
        exact (CyclicCost.correction p hp (w a) i hi).1.le
      · simp only [β,down,α,double,if_neg hij,add_zero]
        exact ((CyclicCost.correction p hp (w a) i hi).2 j).le
  · rw [spike_act]
    congr 1
    funext c
    by_cases h : c = top i <;> simp [pulse,h,x,v,hS]
  · rw [spike_act]
    funext γ c
    by_cases h : c = top i <;> by_cases h' : γ = β <;> simp [spike,pulse,h,h',x,hd]
  · rw [hδ]
    simp [spike,pulse,atom,α,x]
  · intro γ b a' h
    rw [hδ] at h
    by_cases h1 : γ = α
    · by_cases h2 : b = o
      · refine ⟨hpur ?_,h1,h2⟩
        by_contra h3
        exact h (by simp [spike,pulse,atom,h1,h2,x,h3])
      · exact (h (by simp [spike,pulse,h1,h2])).elim
    · exact (h (by simp [spike,h1])).elim

end RankCriteria.EndpointBasis

end
