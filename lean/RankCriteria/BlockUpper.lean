-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.BlockProof
public import RankCriteria.BlockRoot
public import RankCriteria.BlockArithmetic

@[expose] public section
noncomputable section

namespace RankCriteria.BlockUpper

open Module

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
variable {P j r L u b : ℕ}
variable {Z : Type*} [AddCommGroup Z] [Module k Z]
open TraceWord Survival SegmentCount

theorem estimates [Fact (P+1).Prime] [CharP k (P+1)]
    (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : ι → End k V) (G : ι → End k W)
    (hc : ∀ a b, Commute (g a) (g b))
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (U : Fin s → Set V) (hs : ∀ i x, x ∈ U i → ∀ a, g a x ∈ U i)
    (l : List ι) (w : Fin s → List ι) (v : Fin s → V) (hv : ∀ i, v i ∈ U i)
    (R : W →ₗ[k] Z)
    (hn : R (operator G l (M (fun i => operator g (w i) (v i)))) ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin s), (∀ i, (σ i).val / P = i.val / P) →
      R (operator G l (M (fun i => operator g (w (σ i)) (v (σ i))))) =
        (Equiv.Perm.sign σ : ℤ) • R (operator G l (M (fun i => operator g (w i) (v i)))))
    (q : ι → Bool) (hp : 2 ≤ P)
    (hl : l.length = (s+j)*P) (hout : cost (outside q) l ≤ r*P)
    (hw : ∑ i, (w i).length = L)
    (hcap : ∀ i, ∀ x ∈ U i, ∀ a : List ι, operator g a x ≠ 0 →
      a.length ≤ P+1 ∧ cost (inside q) a ≤ P)
    (S : Submodule k V) [FiniteDimensional k S] (hb : finrank k S ≤ b)
    (hcommon : ∀ i, ∀ x ∈ U i, ∀ a : List ι, a.length = P+1 →
      2 ≤ cost (inside q) a → operator g a x ∈ S)
    (hactive : ∀ i, ∀ x ∈ U i, ∀ a : List ι, a.length = P+1 →
      operator g a x ≠ 0 → i.val < u) (hb' : b ≤ r^2) (hj : 1 ≤ j) (t : ℕ) (hr : r ≤ t) :
    j*P+L ≤ u ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u b ∧
    j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (r^2) ∧
    (∀ c : ℕ, 0 < c → u+j ≤ c*P →
      (Real.sqrt (1+4*(c:ℝ)*((j:ℝ)*P+L-(L:ℝ)/P))-1)/(2*c) ≤ (t:ℝ)) ∧
    (∀ a, u = min a s → j*P ≤ a ∧ j*P^3 ≤ (a+P-1)*(P-1)*t^2 + P^2*t) := by
  obtain ⟨hu,hh⟩ := BlockProof.signed M g G hc he U hs l w v hv R hn hperm q hp hl hout hw
    hcap S hb hcommon hactive
  have hcap' : capacity P u b ≤ capacity P u (r^2) := by
    unfold capacity
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_min_left _ hb')) (min_le_min_left _ hb')
  have hh' := hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (P-1) hcap') _)
  refine ⟨hu,hh,hh',fun c hc hs => BlockRoot.root P u L j r t c (by omega) hj hr hc hs hh',?_⟩
  intro a ha
  refine ⟨by omega,BlockArithmetic.endpoints P s a b t j r (by omega) hr
    (hb'.trans (Nat.pow_le_pow_left hr _)) ?_⟩
  rw [← ha]
  exact (Nat.le_add_right _ _).trans hh

end RankCriteria.BlockUpper

end
