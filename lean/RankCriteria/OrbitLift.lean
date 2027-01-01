-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.OrbitScale
public import RankCriteria.OrbitWeights
public import RankCriteria.OrbitExact
public import RankCriteria.CyclicProjection

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitLift

open Module

open CyclicData CyclicStage Rotation EndpointBasis KoszulRows KoszulSpike CyclicProjection
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [Fintype A] [Fintype X] [LinearOrder ι]

/-- Construct the invariant map using the rotation action and its
normalizer. Its degree-zero component extracts each pure coefficient. -/
theorem construct (p a : ℕ) [Fact p.Prime] [CharP k p] (hp : 2 ≤ p)
    (τ γ : Equiv.Perm X) (ht : τ^p = 1) (hg : γ^(p-1) = 1)
    (ha : (a:k) ≠ 0) (hpa : (a:k)^(p-1) = 1)
    (hcov : ∀ x, τ (γ x) = γ ((τ^a) x))
    (hphase : ∀ j : ℕ, 0 < j → j < p-1 → (a:k)^j ≠ 1)
    (pureRow : A → X) (hpur : Function.Injective pureRow)
    (hfix : ∀ b, τ (pureRow b) = pureRow b) (hfix' : ∀ b, γ (pureRow b) = pureRow b)
    (hfree : ∀ x, x ∉ Set.range pureRow →
      Set.InjOn (fun j : ℕ => (τ^j) x) (Finset.range p : Set ℕ))
    (w : A → ι → ℕ) (H : X → ι → ℕ)
    (hH : ∀ b i, H (pureRow b) i = p*w b i)
    (hτ : ∀ x, H (τ x) = H x) (hγ : ∀ x, H (γ x) = H x)
    (o : A) (top : ι → A)
    (htop : ∀ b, (∑ i, w b i) = p-1 → ∀ i j, w (top i) j = if j = i then p-1 else 0)
    (L : ι → End k (A → X → k))
    (hother : ∀ a, (∑ i, w a i) = p-1 → ∀ i j, j ≠ i → L j (pulse k (top i) (pureRow a)) = 0)
    (hnorm : ∀ a, (∑ i, w a i) = p-1 → ∀ i,
      (L i ^ (p-1)) (pulse k (top i) (pureRow a)) = -pulse k o (pureRow a))
    (hw : ∀ a, (∑ i, w a i) ≤ p-1) (ho : ∀ b, w b = 0 → b = o)
    (hp' : ((p-1 : ℕ) : k) ≠ 0)
    (hc : ∀ i j, Commute (L i) (L j)) (hn : ∀ i, (L i)^p = 0)
    (hL : ∀ i (q : ι → ℕ) (f : A → X → k),
      (∀ b x, f b x ≠ 0 → ∀ j, q j + w b j ≤ H x j) →
      ∀ b x, L i f b x ≠ 0 → ∀ j, q j + (if j = i then 1 else 0) + w b j ≤ H x j)
    (hLd : ∀ n i, Commute (L i) (each A (differential k p a τ n)))
    (hLS : ∀ n i, Commute (L i) (each A (symmetry k a γ n)))
    (hμ : ∀ i b x, (∑ j ∈ Finset.range p,
      (L i (fun c => atom k (pureRow c))) b ((τ^j) x)) = 0)
    (hbase : ∀ i b c, (L i (fun a => atom k (pureRow a))) b (pureRow c) = 0) :
    ∃ F : ℕ → Rows k ι A X, F 0 = spike 0 (fun b => atom k (pureRow b)) ∧
      (∀ n, supported p w H n (F n) ∧ act (symmetry k a γ n) (F n) = F n) ∧
      ∀ n, act (differential k p a τ n) (F (n+1)) =
        fun α => ∑ i, term p L i (F n) α := by
  have hinv := fun b => OrbitWeights.invariant p a hp hpa γ (pureRow b) (hfix' b)
  obtain ⟨hperiod,hcomm⟩ := OrbitScale.compatibility p a hp τ γ ht hg ha hpa hcov
  have hexact := OrbitExact.exactness p hp τ ht pureRow hfix hfree a ha
  refine CyclicProjection.construct p hp w H pureRow hpur hH o top htop
    (differential k p a τ) (symmetry k a γ) L
    (fun b => OrbitWeights.kills p a hp τ _ (hfix b)) (fun b => (hinv b).1)
    hother hnorm hw ho hp' hc hn hL hLd hLS hperiod hcomm ?_
    (OrbitWeights.preserves p a τ H hτ) hexact (a:k) hphase ?_ (fun b => (hinv b).2) ?_
  · intro n f x h
    change (a:k)^((n+1)/2) * f (γ x) = 0
    rw [h _ (hγ x),mul_zero]
  · intro n f h b
    have hh := congrFun h (pureRow b)
    change phase (a:k) n * f (γ (pureRow b)) = _ at hh
    rwa [hfix'] at hh
  · intro i b
    have h := hexact 1 (L i (fun c => atom k (pureRow c)) b) (by
      rw [differential, if_neg (by decide : ¬ Even 1), CyclicNorm.norm]
      funext x
      simp only [LinearMap.sum_apply,Finset.sum_apply,power]
      exact hμ i b x) (hbase i b)
    simpa [differential] using h

end RankCriteria.OrbitLift

end
