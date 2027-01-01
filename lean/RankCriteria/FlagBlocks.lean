-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.BlockLowering
public import RankCriteria.FlagImages

@[expose] public section
noncomputable section

namespace RankCriteria.FlagBlocks

open Module

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
variable {P j r L u b : ℕ}
variable {Z : Type*} [AddCommGroup Z] [Module k Z]
open TraceWord Survival SegmentCount
variable {I Y D Γ : Type*} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    [AddCommGroup D] [Module k D] {n : ℕ}
open Projection ExteriorRows FlagImages

private theorem triangle (σ : Fin r → Fin n) (hσ : Monotone σ) :
    triangularBound σ ≤ r^2 := by
  rw [← (card_step_pairs σ hσ).2]
  exact le_trans (Finset.card_filter_le _ _) (by simp [sq])

theorem terminal [Fact (P+1).Prime] [CharP k (P+1)]
    (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : (Fin r ⊕ I) → End k V) (G : (Fin r ⊕ I) → End k W)
    (hc : ∀ a b, Commute (g a) (g b))
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (U : Fin s → Set V) (hs : ∀ i x, x ∈ U i → ∀ a, g a x ∈ U i)
    (l : List (Fin r ⊕ I)) (w : Fin s → List (Fin r ⊕ I)) (v : Fin s → V) (hv : ∀ i, v i ∈ U i)
    (R : W →ₗ[k] Z)
    (hn : R (operator G l (M (fun i => operator g (w i) (v i)))) ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin s), (∀ i, (σ i).val / P = i.val / P) →
      R (operator G l (M (fun i => operator g (w (σ i)) (v (σ i))))) =
        (Equiv.Perm.sign σ : ℤ) • R (operator G l (M (fun i => operator g (w i) (v i)))))
    (hp : 2 ≤ P)
    (hl : l.length = (s+j)*P) (hout : cost (outside Sum.isLeft) l ≤ r*P)
    (hw : ∑ i, (w i).length = L)
    (htop : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), operator g a x ≠ 0 →
      a.length ≤ P+1)
    (hactive : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      operator g a x ≠ 0 → i.val < u)
    (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] Y)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k Y)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i))
    (E : Γ → List (Fin r ⊕ I) → Y →ₗ[k] k)
    (hσ : Monotone σ)
    (hbd : ∀ γ i xs, boundary (E γ) (fun x => f i (e x)) [] xs = 0)
    (ψ : (Γ → List (Fin r ⊕ I) → k) →ₗ[k] V)
    (hlower : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      2 ≤ cost (inside Sum.isLeft) a → operator g a x ≠ 0 →
      ∃ z : Fin r, Sum.inl z ∈ a ∧ ∃ y ∈ S n, operator g a x = ψ (remove E z y))
    (hj : 1 ≤ j) (hr : r ≤ finrank k Y) :
    j*P+L ≤ u ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (triangularBound σ) ∧
    j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (r^2) ∧
    (∀ c : ℕ, 0 < c → u+j ≤ c*P →
      (Real.sqrt (1+4*(c:ℝ)*((j:ℝ)*P+L-(L:ℝ)/P))-1)/(2*c) ≤ (finrank k Y:ℝ)) ∧
    (∀ a, u = min a s → j*P ≤ a ∧ j*P^3 ≤ (a+P-1)*(P-1)*(finrank k Y)^2 + P^2*finrank k Y) := by
  have hdim := FlagImages.estimate σ e f H S hH h0 hcut hg E hσ hbd
  obtain ⟨hspan,_⟩ := FlagRows.rows σ e f H S hH h0 hcut hg
  exact BlockLowering.combine M g G hc he U hs l w v hv R hn hperm hp hl hout hw htop hactive
    (S n) _ hspan (remove E) ψ hdim hlower (triangle σ hσ) hj hr

theorem terminal_one [Fact (P+1).Prime] [CharP k (P+1)]
    (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : (Fin r ⊕ I) → End k V) (G : (Fin r ⊕ I) → End k W)
    (hc : ∀ a b, Commute (g a) (g b))
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (U : Fin s → Set V) (hs : ∀ i x, x ∈ U i → ∀ a, g a x ∈ U i)
    (l : List (Fin r ⊕ I)) (w : Fin s → List (Fin r ⊕ I)) (v : Fin s → V) (hv : ∀ i, v i ∈ U i)
    (R : W →ₗ[k] Z)
    (hn : R (operator G l (M (fun i => operator g (w i) (v i)))) ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin s), (∀ i, (σ i).val / P = i.val / P) →
      R (operator G l (M (fun i => operator g (w (σ i)) (v (σ i))))) =
        (Equiv.Perm.sign σ : ℤ) • R (operator G l (M (fun i => operator g (w i) (v i)))))
    (hp : 2 ≤ P)
    (hl : l.length = (s+j)*P) (hout : cost (outside Sum.isLeft) l ≤ r*P)
    (hw : ∑ i, (w i).length = L)
    (htop : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), operator g a x ≠ 0 →
      a.length ≤ P+1)
    (hactive : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      operator g a x ≠ 0 → i.val < u)
    (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] Y)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k Y)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i))
    (E : List (Fin r ⊕ I) → Y →ₗ[k] k)
    (hσ : Monotone σ)
    (hbd : ∀ i xs, boundary E (fun x => f i (e x)) [] xs = 0)
    (ψ : ((I → k) × (Fin r → k)) →ₗ[k] V)
    (hlower : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      2 ≤ cost (inside Sum.isLeft) a → operator g a x ≠ 0 →
      ∃ z : Fin r, Sum.inl z ∈ a ∧ ∃ y ∈ S n, operator g a x = ψ (removeOne E z y))
    (hj : 1 ≤ j) (hr : r ≤ finrank k Y) :
    j*P+L ≤ u ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (min (triangularBound σ) (Nat.choose (r+1) 2 + (r-1))) ∧
    j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (r^2) ∧
    (∀ c : ℕ, 0 < c → u+j ≤ c*P →
      (Real.sqrt (1+4*(c:ℝ)*((j:ℝ)*P+L-(L:ℝ)/P))-1)/(2*c) ≤ (finrank k Y:ℝ)) ∧
    (∀ a, u = min a s → j*P ≤ a ∧ j*P^3 ≤ (a+P-1)*(P-1)*(finrank k Y)^2 + P^2*finrank k Y) := by
  have hdim := FlagImages.estimate_one σ e f H S hH h0 hcut hg E hσ hbd
  obtain ⟨hspan,_⟩ := FlagRows.rows σ e f H S hH h0 hcut hg
  exact BlockLowering.combine M g G hc he U hs l w v hv R hn hperm hp hl hout hw htop hactive
    (S n) _ hspan (removeOne E) ψ hdim hlower ((min_le_left _ _).trans (triangle σ hσ)) hj hr

end RankCriteria.FlagBlocks

end
