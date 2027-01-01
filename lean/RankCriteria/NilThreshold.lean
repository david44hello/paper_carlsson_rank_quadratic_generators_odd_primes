-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Nilpotent

@[expose] public section
noncomputable section

namespace RankCriteria.NilThreshold

open Module

variable {k T : Type*} [Field k] [Infinite k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- Commuting nilpotent cut for the two characteristic ranges.
The dimension on the left is codimension in the original operator space. -/
theorem cut (b : ℕ) (hchar : ringChar k = 0 ∨ b < ringChar k)
    (N : Submodule k (End k T))
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, Commute x y) (hn : ∀ x ∈ N, IsNilpotent x) :
    ∃ H : Submodule k (End k T), H ≤ N ∧
      finrank k (N ⧸ H.comap N.subtype) ≤ finrank k T / (b+1) ∧
      ∀ a : Fin (2*b+2) → End k T, (∀ i, a i ∈ H) → (List.ofFn a).prod = 0 := by
  have hsmall (n : ℕ) (hn : 0 < n) (hn' : n ≤ b) : (n : k) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff k (ringChar k) n).mp h
    rcases hchar with hzero | hpos
    · rw [hzero, zero_dvd_iff] at hd
      omega
    · exact (not_lt_of_ge (Nat.le_of_dvd hn hd)) (hn'.trans_lt hpos)
  obtain ⟨H, hH, he, hprod⟩ := Nilpotent.commuting_cut b hsmall N hcomm hn
  refine ⟨H, hH, ?_, ?_⟩
  · have hdim := Submodule.finrank_quotient_add_finrank (H.comap N.subtype)
    have hle := Submodule.finrank_mono (show H ≤ (H.comap N.subtype).map N.subtype from
      fun x hx => ⟨⟨x,hH hx⟩, hx, rfl⟩)
    rw [Submodule.finrank_map_subtype_eq] at hle
    omega
  · intro a ha
    exact hprod _ (List.length_ofFn) (fun x hx => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ha i)

end RankCriteria.NilThreshold

end
