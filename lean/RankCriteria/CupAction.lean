-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupData

@[expose] public section
noncomputable section

namespace RankCriteria.CupAction

open Module

open CupData Weight
variable {k V : Type*} [Field k] [Ring V] [Algebra k V]
    {m n : ℕ}

private lemma divisor_even_zero (x y : Monomial m n) (hx : x.2 = 0)
    (hy : y ∈ divisors x) : y.2 = 0 := by
  unfold divisors at hy
  have h := (Finset.mem_product.mp hy).2
  funext i
  have hi : y.2 i < x.2 i + 1 :=
    Finset.mem_range.mp (Fintype.mem_piFinset.mp h i)
  simpa [hx] using hi

theorem fixed (v : Monomial m n → V)
    (hv : v (∅, 0) = 1)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ t : k, t ≠ 0 ∧
      v x * v y = t • v (joinWord x y))
    (x : Monomial m n) (hx : x.2 = 0)
    (hgen : Submodule.span k (v '' (divisors x : Set (Monomial m n))) = ⊤)
    (P : ℕ) (hP : 0 < P) (a : Fin n → ℕ)
    (F : ℕ → Submodule k V) (ho : ∀ i, v ({i}, 0) ∈ F P)
    (hj : ∀ j, F j = Submodule.span k (v '' {z | z ∈ divisors x ∧ cost P a z ≤ j})) :
    F (P-1) ≤ Submodule.span k ({1} : Set V) ∧
    ∀ (σ : V →ₐ[k] V) (O : Submodule k V), Disjoint O (Submodule.span k ({1} : Set V)) →
      (∀ i, σ (v ({i},0)) - v ({i},0) ∈ O) →
      (∀ z ∈ F P, σ z - z ∈ F (P-1)) →
      ∀ z, σ z = z := by
  have hlow : F (P-1) ≤ Submodule.span k ({1} : Set V) := by
    rw [hj (P-1)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, ⟨hy, hc⟩, rfl⟩
    have he := divisor_even_zero x y hx hy
    have hbound : y.1.card * P ≤ P - 1 := by
      unfold cost at hc
      exact (Nat.le_add_right _ _).trans hc
    have hodd : y.1 = ∅ := by
      by_contra hne
      have hpos : 1 ≤ y.1.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle : P ≤ y.1.card * P := by
        simpa using Nat.mul_le_mul_right P hpos
      omega
    have hy0 : y = (∅, 0) := Prod.ext hodd he
    rw [hy0, hv]
    exact Submodule.subset_span (by simp)
  refine ⟨hlow, ?_⟩
  intro σ O hdis hdeg hdrop
  have hsingle : ∀ i : Fin m, σ (v ({i}, 0)) = v ({i}, 0) := by
    intro i
    apply sub_eq_zero.mp
    have hmem : σ (v ({i}, 0)) - v ({i}, 0) ∈
        O ⊓ Submodule.span k ({1} : Set V) :=
      ⟨hdeg i, hlow (hdrop _ (ho i))⟩
    rw [hdis.eq_bot] at hmem
    simpa using hmem
  have hword : ∀ A : Finset (Fin m), σ (v (A, 0)) = v (A, 0) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      rw [hv, map_one]
    | @insert i A hi ih =>
      have hd : Disjoint ({i} : Finset (Fin m)) A := by
        simp [hi]
      obtain ⟨t, ht, hmul⟩ := hprod ({i}, 0) (A, 0) hd
      have hu : ({i} : Finset (Fin m)) ∪ A = insert i A := by
        ext j
        simp
      have hmul' : v ({i}, 0) * v (A, 0) = t • v (insert i A, 0) := by
        simpa only [joinWord, hu, zero_add] using hmul
      have heq : v (insert i A, 0) = t⁻¹ • (v ({i}, 0) * v (A, 0)) := by
        rw [hmul', smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [heq, Algebra.smul_def, map_mul, σ.commutes, map_mul, hsingle i, ih]
  intro z
  have hz : z ∈ Submodule.span k (v '' (divisors x : Set (Monomial m n))) := by
    rw [hgen]
    simp
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨A, b⟩, hw, rfl⟩ := hy
    have hb : b = 0 := divisor_even_zero x (A, b) hx hw
    subst b
    exact hword A
  | zero =>
    exact map_zero σ
  | add y w _ _ hy hw =>
    rw [map_add, hy, hw]
  | smul t y _ hy =>
    rw [Algebra.smul_def, map_mul, σ.commutes, hy]

end RankCriteria.CupAction

end
