-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.CyclicLift
public import RankCriteria.EndpointBasis
public import RankCriteria.KoszulSquare
public import RankCriteria.KoszulSupport
public import RankCriteria.KoszulCommute

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicProjection

open Module

open CyclicData CyclicStage KoszulRows KoszulSpike EndpointBasis
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [Fintype A] [Fintype X] [LinearOrder ι]

private theorem first (p : ℕ) (L : ι → End k (A → X → k)) (d : End k (X → k))
    (f : A → X → k) (hf : ∀ i b, (L i f) b ∈ LinearMap.range d) :
    ∀ α b, delta p L (spike 0 f) α b ∈ LinearMap.range d := by
  classical
  intro α b
  change (∑ i, term p L i (spike 0 f) α) b ∈ _
  rw [Finset.sum_apply]
  refine Submodule.sum_mem _ ?_
  intro i _
  by_cases hi : 0 < α i
  · by_cases h : down α i = 0
    · have hi' : α i = 1 := by
        have he := congrFun h i
        simp [down] at he
        omega
      have hj : jump p (α i) = 1 := by simp [hi',jump]
      simp only [term, if_pos hi, hj, pow_one, spike, if_pos h, Pi.smul_apply]
      exact Submodule.smul_mem _ _ (hf i b)
    · simp [term,hi,spike,h]
  · simp [term,hi]

/-- An invariant cochain map in resolution coordinates, from the cyclic
row differential, commuting horizontal operators and their action on
monomial coefficients. -/
theorem construct (p : ℕ) (hp : 2 ≤ p) (w : A → ι → ℕ) (H : X → ι → ℕ)
    (pureRow : A → X) (hpur : Function.Injective pureRow) (hH : ∀ a i, H (pureRow a) i = p * w a i)
    (o : A) (top : ι → A)
    (htop : ∀ b, (∑ i, w b i) = p-1 → ∀ i j, w (top i) j = if j = i then p-1 else 0)
    (d S : ℕ → End k (X → k)) (L : ι → End k (A → X → k))
    (hd : ∀ a, d (2*(p-1)-2) (atom k (pureRow a)) = 0)
    (hS : ∀ a, S (2*(p-1)-1) (atom k (pureRow a)) = atom k (pureRow a))
    (hfree : ∀ a, (∑ i, w a i) = p-1 → ∀ i j, j ≠ i → L j (pulse k (top i) (pureRow a)) = 0)
    (hnorm : ∀ a, (∑ i, w a i) = p-1 → ∀ i,
      (L i ^ (p-1)) (pulse k (top i) (pureRow a)) = -pulse k o (pureRow a))
    (hw : ∀ a, (∑ i, w a i) ≤ p-1) (ho : ∀ b, w b = 0 → b = o)
    (hp' : ((p-1 : ℕ) : k) ≠ 0)
    (hc : ∀ i j, Commute (L i) (L j)) (hn : ∀ i, (L i)^p = 0)
    (hL : ∀ i (q : ι → ℕ) (f : A → X → k),
      (∀ b x, f b x ≠ 0 → ∀ j, q j + w b j ≤ H x j) →
      ∀ b x, L i f b x ≠ 0 → ∀ j, q j + (if j = i then 1 else 0) + w b j ≤ H x j)
    (hLd : ∀ n i, Commute (L i) (each A (d n)))
    (hLS : ∀ n i, Commute (L i) (each A (S n)))
    (hperiod : ∀ n, S n ^ (p-1) = 1)
    (hcomm : ∀ n f, d n (S (n+1) f) = S n (d n f))
    (hstable : ∀ n f x, (∀ y, H y = H x → f y = 0) → S n f x = 0)
    (hpres : ∀ n f x, (∀ y, H y = H x → f y = 0) → d n f x = 0)
    (hrange : ∀ n b, d n b = 0 → (∀ a, b (pureRow a) = 0) →
      b ∈ LinearMap.range (d (n+1)))
    (ζ : k) (hphase : ∀ j : ℕ, 0 < j → j < p-1 → ζ^j ≠ 1)
    (heigen : ∀ n f, S n f = f → ∀ a, phase ζ n * f (pureRow a) = f (pureRow a))
    (hS₀ : ∀ a, S 0 (atom k (pureRow a)) = atom k (pureRow a))
    (hμ : ∀ i b, (L i (fun a => atom k (pureRow a))) b ∈ LinearMap.range (d 0)) :
    ∃ F : ℕ → Rows k ι A X, F 0 = spike 0 (fun a => atom k (pureRow a)) ∧
      (∀ n, supported p w H n (F n) ∧ act (S n) (F n) = F n) ∧
      ∀ n, act (d n) (F (n+1)) = delta p L (F n) := by
  classical
  have hnatural (g : End k (X → k)) (h : ∀ i, Commute (L i) (each A g))
      (F : Rows k ι A X) : act g (delta p L F) = delta p L (act g F) :=
    funext fun α => KoszulCommute.naturality p L (each A g) h F α
  refine CyclicLift.construct p hp w H hw o ho pureRow hH hp' d S (delta p L)
    (KoszulSquare.square p L hp hc hn) (KoszulSupport.shift p w H hp L hL)
    (fun n => hnatural _ (hLd n)) (fun n => hnatural _ (hLS n))
    hperiod hcomm hstable hpres hrange ζ hphase heigen
    (EndpointBasis.correct p hp w H pureRow hpur hH o top htop d S L hd hS hfree hnorm)
    _ ?_ ?_ (first p L _ _ hμ)
  · intro α b x hne
    have ha : α = 0 := by
      by_contra h
      exact hne (by simp [spike,h])
    have hx : x = pureRow b := by
      by_contra h
      exact hne (by simp [spike,ha,atom,h])
    subst α x
    refine ⟨by simp,fun i => ?_⟩
    simp only [Pi.zero_apply,expense,Nat.zero_div,mul_zero,Nat.zero_mod,add_zero,zero_add,hH]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · funext α b
    change S 0 (spike 0 (fun a => atom k (pureRow a)) α b) = _
    by_cases ha : α = 0 <;> simp [spike,ha,hS₀]

end RankCriteria.CyclicProjection

end
