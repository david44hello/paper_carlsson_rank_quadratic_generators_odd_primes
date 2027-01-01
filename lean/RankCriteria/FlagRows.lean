-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.ExteriorRows

@[expose] public section
noncomputable section

namespace RankCriteria.FlagRows

open Module

open ExteriorRows
variable {k G I D : Type*} [Field k] [AddCommGroup G] [Module k G]
    [AddCommGroup D] [Module k D] {r n : ℕ}

/-- An adapted basis identifies every new block with generators modulo
the earlier space. The last space is spanned by all the selected rows. -/
theorem rows (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] G)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k G)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i)) :
    S n = Submodule.span k (Set.range fun b => f (σ b) (e (.inl b))) ∧
    ∀ (i : Fin n) (x : Fin r ⊕ I), i.val < level σ x →
      f i (e x) ∈ prior k σ (fun j y => f j (e y)) i := by
  have hstay : ∀ (i : Fin n) (x : Fin r ⊕ I), i.val < level σ x →
      f i (e x) ∈ S i.val := by
    intro i x hx
    have he : e x ∈ H (i.val + 1) := by
      rw [hH (i.val + 1) (Nat.succ_le_of_lt i.isLt)]
      exact Submodule.subset_span ⟨x, Nat.succ_le_of_lt hx, rfl⟩
    rw [hcut i] at he
    exact (Submodule.mem_inf.mp he).2
  let T : ℕ → Set G := fun j =>
    {z | ∃ b, (σ b).val < j ∧ z = f (σ b) (e (.inl b))}
  have hspan : ∀ j ≤ n, S j = Submodule.span k (T j) := by
    intro j
    induction j with
    | zero =>
        intro _
        simp [T, h0]
    | succ j ih =>
        intro hj
        have hj' : j ≤ n := Nat.le_of_succ_le hj
        let i : Fin n := ⟨j, hj⟩
        have hprev := ih hj'
        have hsub : S j ≤ Submodule.span k (T (j + 1)) := by
          rw [hprev]
          apply Submodule.span_le.mpr
          rintro z ⟨b, hb, rfl⟩
          exact Submodule.subset_span ⟨b, Nat.lt_succ_of_lt hb, rfl⟩
        have hstep : S (j + 1) = S j ⊔ (H j).map (f i) := hg i
        rw [hstep]
        refine le_antisymm (sup_le hsub ?_) ?_
        · rw [hH j hj']
          apply Submodule.map_le_iff_le_comap.mpr
          apply Submodule.span_le.mpr
          rintro z ⟨x, hx, rfl⟩
          change f i (e x) ∈ Submodule.span k (T (j + 1))
          rcases eq_or_lt_of_le hx with heq | hlt
          · cases x with
            | inl b =>
                change j = (σ b).val at heq
                have hbi : σ b = i := Fin.ext heq.symm
                apply Submodule.subset_span
                exact ⟨b, Nat.lt_succ_of_le heq.symm.le, by rw [hbi]⟩
            | inr a =>
                change j = n at heq
                exact (Nat.ne_of_lt (show j < n from hj) heq).elim
          · exact hsub (hstay i x hlt)
        · apply Submodule.span_le.mpr
          rintro z ⟨b, hb, rfl⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | heq
          · apply (show S j ≤ S j ⊔ (H j).map (f i) from le_sup_left)
            rw [hprev]
            exact Submodule.subset_span ⟨b, hlt, rfl⟩
          · have hbi : σ b = i := Fin.ext heq
            have he : e (.inl b) ∈ H j := by
              rw [hH j hj']
              exact Submodule.subset_span ⟨.inl b, heq.symm.le, rfl⟩
            apply (show (H j).map (f i) ≤ S j ⊔ (H j).map (f i) from le_sup_right)
            exact ⟨e (.inl b), he, by rw [hbi]⟩
  constructor
  · have hall : T n = Set.range (fun b => f (σ b) (e (.inl b))) := by
      ext z
      constructor
      · rintro ⟨b, _, hz⟩
        exact ⟨b, hz.symm⟩
      · rintro ⟨b, rfl⟩
        exact ⟨b, (σ b).isLt, rfl⟩
    rw [hspan n le_rfl, hall]
  · intro i x hx
    have hm := hstay i x hx
    rw [hspan i.val i.isLt.le] at hm
    exact hm

end RankCriteria.FlagRows

end
