-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.OrbitMarker
public import RankCriteria.SlotOrbits

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitSum

open Module

open SlotMaps
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A] [DecidableEq A]

theorem collapse (f : (ZMod p → A) → ZMod p)
    (hf : ∀ x, f (rotation p A x) = f x) :
    ∑ x, f x = ∑ b : A, f (pureRow p b) := by
  classical
  let τ := rotation p A
  have hp : p.Prime := Fact.out
  have hfix (a : A) : τ (pureRow p a) = pureRow p a := by
    rfl
  obtain ⟨ht, _, _, hfree⟩ := SlotOrbits.cycles p A 1
  obtain ⟨m, hm⟩ := OrbitMarker.mark (k := ZMod p) p hp.two_le τ ht
    (pureRow p : A → ZMod p → A) hfix hfree
  let s : Finset (ZMod p → A) :=
    Finset.univ.image (pureRow p : A → ZMod p → A)
  have hs (x : ZMod p → A) :
      x ∈ s ↔ x ∈ Set.range (pureRow p : A → ZMod p → A) := by
    simp [s, Set.mem_range]
  have hfix_pow (a : A) (j : ℕ) :
      (τ ^ j) (pureRow p a) = pureRow p a := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, hfix, ih]
  have hf_pow (x : ZMod p → A) (j : ℕ) :
      f ((τ ^ j) x) = f x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (hf ((τ ^ j) x)).trans ih
  have hmem (x : ZMod p → A) (j : ℕ) :
      (τ ^ j) x ∈ s ↔ x ∈ s := by
    rw [hs, hs]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, (τ ^ j).injective ((hfix_pow a j).trans ha)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, (hfix_pow a j).symm⟩
  let w : (ZMod p → A) → ZMod p :=
    fun x => if x ∈ s then 0 else m x
  have hw (x : ZMod p → A) :
      (∑ j ∈ Finset.range p, w ((τ ^ j) x)) =
        if x ∈ s then 0 else 1 := by
    by_cases hx : x ∈ s
    · simp only [w, hmem, if_pos hx, Finset.sum_const_zero]
    · simp only [w, hmem, if_neg hx]
      exact hm x (mt (hs x).mpr hx)
  have hzero :
      (∑ x, f x * ∑ j ∈ Finset.range p, w ((τ ^ j) x)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _j ∈ Finset.range p, ∑ x, f x * w x := by
        refine Finset.sum_congr rfl ?_
        intro j _
        calc
          _ = ∑ x, f ((τ ^ j) x) * w ((τ ^ j) x) := by
            simp only [hf_pow]
          _ = ∑ x, f x * w x :=
            Equiv.sum_comp (τ ^ j) (fun x => f x * w x)
      _ = 0 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul]
  have hfilter : (Finset.univ.filter fun x => x ∈ s) = s := by
    ext x
    simp
  calc
    ∑ x, f x =
        (∑ x, if x ∈ s then f x else 0) +
        ∑ x, f x * ∑ j ∈ Finset.range p, w ((τ ^ j) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [hw]
      by_cases hx : x ∈ s <;> simp [hx]
    _ = ∑ x ∈ s, f x := by
      rw [hzero, add_zero, ← Finset.sum_filter, hfilter]
    _ = ∑ b : A, f (pureRow p b) := by
      unfold s
      refine Finset.sum_image ?_
      intro a _ b _ hab
      exact congrFun hab (0 : ZMod p)

end RankCriteria.OrbitSum

end
