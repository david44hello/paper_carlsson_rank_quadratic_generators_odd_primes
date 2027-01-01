-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.BlockCore
public import RankCriteria.BlockOrbit
public import RankCriteria.SignedBlock

@[expose] public section
noncomputable section

namespace RankCriteria.BlockProof

open Module

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
variable {P j r L u b : ℕ}
variable {Z : Type*} [AddCommGroup Z] [Module k Z]
open TraceWord Survival SegmentCount

theorem signed [Fact (P+1).Prime] [CharP k (P+1)]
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
      operator g a x ≠ 0 → i.val < u) :
    j*P+L ≤ u ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u b := by
  classical
  have hcard : (Nat.card (BlockOrbit.blocks P s) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k (P+1) _]
    exact BlockOrbit.unit P (Fact.out) s
  have h2 : (2 : k) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := k) (n := 2), Ne, CharP.cast_eq_zero_iff k (P+1) _]
    exact Nat.not_dvd_of_pos_of_lt (by decide : (0:ℕ) < 2) (show 2 < P+1 by omega)
  obtain ⟨N,hN,hn',halt⟩ := SignedBlock.alternate M g G he (BlockOrbit.blocks P s) hcard h2
    (R.comp (operator G l)) (fun i => operator g (w i) (v i)) hn (fun σ => hperm σ.val σ.property)
  have hnon : operator G l (N (fun i => operator g (w i) (v i))) ≠ 0 := by
    intro h
    apply hn'
    rw [LinearMap.comp_apply,h,map_zero]
  refine BlockCore.common N g G hc hN U hs l w v hv hnon q (by omega) hl hout hw hcap S hb
    hcommon hactive ?_
  intro x i j hij heq
  refine halt x i j hij ?_
  intro t
  by_cases hi : t = i
  · subst t; simpa using heq.symm
  by_cases hj : t = j
  · subst t; simpa using heq
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

end RankCriteria.BlockProof

end
