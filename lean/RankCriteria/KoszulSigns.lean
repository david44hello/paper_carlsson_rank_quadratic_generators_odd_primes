-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.KoszulRows

@[expose] public section
noncomputable section

namespace RankCriteria.KoszulSigns

open Module

open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]

private lemma sum_down (α : ι → ℕ) (i : ι) (hi : 0 < α i)
    (s : Finset ι) (his : i ∈ s) :
    (∑ j ∈ s, down α i j) + 1 = ∑ j ∈ s, α j := by
  have hrest : (∑ j ∈ s.erase i, down α i j) = ∑ j ∈ s.erase i, α j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [down, if_neg (Finset.mem_erase.mp hj).1]
  have hself : down α i i + 1 = α i := by
    simp only [down, if_pos rfl]
    exact Nat.sub_add_cancel hi
  rw [← Finset.sum_erase_add s (down α i) his,
      ← Finset.sum_erase_add s α his, hrest, Nat.add_assoc, hself]

theorem shift (α : ι → ℕ) (i j : ι) (hi : 0 < α i) (hij : i < j) :
    sign k (down α i) j = - sign k α j ∧ sign k (down α j) i = sign k α i := by
  constructor
  · have h := sum_down α i hi (Finset.univ.filter (fun t => t < j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)
    unfold sign
    rw [← h, pow_succ, mul_neg_one, neg_neg]
  · unfold sign
    apply congrArg (fun n : ℕ => (-1 : k) ^ n)
    refine Finset.sum_congr rfl ?_
    intro t ht
    have hti : t < i := (Finset.mem_filter.mp ht).2
    have htj : t ≠ j := ne_of_lt (lt_trans hti hij)
    simp only [down, if_neg htj]

theorem decrease (α : ι → ℕ) (i : ι) (hi : 0 < α i) :
    (∑ j, down α i j) + 1 = ∑ j, α j := by
  exact sum_down α i hi Finset.univ (Finset.mem_univ i)

end RankCriteria.KoszulSigns

end
