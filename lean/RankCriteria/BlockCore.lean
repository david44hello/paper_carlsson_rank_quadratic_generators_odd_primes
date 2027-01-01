-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Survival
public import RankCriteria.LocalBlock
public import RankCriteria.SegmentCount
public import RankCriteria.FullCost

@[expose] public section
noncomputable section

namespace RankCriteria.BlockCore

open Module

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
variable {P j r L u b : ℕ}
open TraceWord Survival SegmentCount Finset

theorem common (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : ι → End k V) (G : ι → End k W)
    (hc : ∀ a b, Commute (g a) (g b))
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (U : Fin s → Set V) (hs : ∀ i x, x ∈ U i → ∀ a, g a x ∈ U i)
    (l : List ι) (w : Fin s → List ι) (v : Fin s → V) (hv : ∀ i, v i ∈ U i)
    (hn : operator G l (M (fun i => operator g (w i) (v i))) ≠ 0)
    (q : ι → Bool) (hp : 1 ≤ P)
    (hl : l.length = (s+j)*P) (hout : cost (outside q) l ≤ r*P)
    (hw : ∑ i, (w i).length = L)
    (hcap : ∀ i, ∀ x ∈ U i, ∀ a : List ι, operator g a x ≠ 0 →
      a.length ≤ P+1 ∧ cost (inside q) a ≤ P)
    (S : Submodule k V) [FiniteDimensional k S] (hb : finrank k S ≤ b)
    (hcommon : ∀ i, ∀ x ∈ U i, ∀ a : List ι, a.length = P+1 →
      2 ≤ cost (inside q) a → operator g a x ∈ S)
    (hactive : ∀ i, ∀ x ∈ U i, ∀ a : List ι, a.length = P+1 →
      operator g a x ≠ 0 → i.val < u)
    (ha : ∀ x : Fin s → V, ∀ i j, i ≠ j → i.val / P = j.val / P → x i = x j → M x = 0) :
    j*P+L ≤ u ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u b := by
  obtain ⟨t,z,hz,hM,hcost⟩ := inputs M g G hc he U hs l w v hv hn
  let y := fun i => operator g (t i) (z i)
  have hny (i) : y i ≠ 0 := fun h => hM (M.map_coord_zero i h)
  let X := fun i => cost (outside q) (t i)
  let Y := fun i => cost (inside q) (t i)
  have hlen (i) : X i + Y i = (t i).length := total q _
  have hout' : (∑ i, X i) ≤ r*P + L := by
    unfold X
    rw [hcost, add_comm]
    exact Nat.add_le_add hout (hw ▸ sum_le_sum (fun i _ =>
      le_trans (Nat.le_add_right _ _) (total q (w i)).le))
  have hall : (s+j)*P + L ≤ ∑ i, (X i + Y i) := by
    unfold X Y
    rw [sum_add_distrib, hcost, hcost, add_add_add_comm, ← sum_add_distrib]
    simp_rw [total, hw, hl, add_comm L]
    exact le_rfl
  have hsize i := hcap i _ (hz i) _ (hny i)
  let A := univ.filter (fun i => X i + Y i = P+1)
  let B := A.filter (fun i => 2 ≤ Y i)
  obtain ⟨h₁,h₂⟩ := FullCost.full P j L r hp X Y hall hout'
    (fun i => (hlen i).le.trans (hsize i).1) (fun i => (hsize i).2)
  have hA : ∀ i ∈ A, (t i).length = P+1 := fun i hi =>
    (hlen i).symm.trans (mem_filter.mp hi).2
  have hU : ∀ i ∈ A, i.val < u := fun i hi =>
    hactive i _ (hz i) _ (hA i hi) (hny i)
  have hcard : A.card ≤ u := by
    rw [← card_range u]
    exact card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr (hU i hi))
      Fin.val_injective.injOn
  refine ⟨h₁.trans hcard,h₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)⟩
  apply SegmentCount.pack P u b hp B (fun i hi => hU i (mem_filter.mp hi).1)
  intro d
  refine le_trans (LocalBlock.dimension M y S _ hM ?_ ?_) hb
  · intro i hi
    obtain ⟨hB,_⟩ := mem_filter.mp hi
    obtain ⟨hAi,hYi⟩ := mem_filter.mp hB
    exact hcommon i _ (hz i) _ (hA i hAi) hYi
  · intro x i hi j hj hij
    exact ha x i j hij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end RankCriteria.BlockCore

end
