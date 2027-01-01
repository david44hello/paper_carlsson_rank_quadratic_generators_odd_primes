-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.WordIdeal

open Module

variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]

open scoped Pointwise in
private theorem word_span (J : Ideal R) (y : ι → J)
    (hy : Ideal.span (Set.range fun i => (y i).val) = J) (t : ℕ) :
    Ideal.span {a : R | ∃ l : List ι, l.length = t ∧
      (l.map fun i => (y i).val).prod = a} = J ^ t := by
  induction t with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      apply top_unique
      intro a _
      rw [← mul_one a]
      apply Ideal.mul_mem_left
      exact Ideal.subset_span ⟨[], rfl, by simp⟩
  | succ n ih =>
      calc
        _ = Ideal.span ((Set.range fun i => (y i).val) *
            {a : R | ∃ l : List ι, l.length = n ∧
              (l.map fun i => (y i).val).prod = a}) := by
          apply congrArg (fun s : Set R => Ideal.span s)
          ext a
          constructor
          · rintro ⟨l, hl, rfl⟩
            cases l with
            | nil => simp at hl
            | cons i l =>
                refine ⟨(y i).val, ⟨i, rfl⟩,
                  (l.map fun j => (y j).val).prod,
                  ⟨l, Nat.succ.inj hl, rfl⟩, ?_⟩
                simp
          · rintro ⟨a, ⟨i, rfl⟩, b, ⟨l, hl, rfl⟩, rfl⟩
            exact ⟨i :: l, by simp [hl], by simp⟩
        _ = J ^ (n + 1) := by
          rw [← Ideal.span_mul_span, hy, ih, pow_succ']

private theorem word_mem_iff (J : Ideal R) (y : ι → J)
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (q : ℕ) (v : V) (T : Submodule R V) :
    (∀ a ∈ J ^ q, a • v ∈ T) ↔
    ∀ l : List ι, l.length = q → (l.map fun i => (y i).val).prod • v ∈ T := by
  let I : Ideal R :=
    { carrier := {a : R | a • v ∈ T}
      zero_mem' := by
        change (0 : R) • v ∈ T
        rw [zero_smul]
        exact T.zero_mem
      add_mem' := by
        intro a b ha hb
        change (a + b) • v ∈ T
        rw [add_smul]
        exact T.add_mem ha hb
      smul_mem' := by
        intro r a ha
        change (r * a) • v ∈ T
        rw [mul_smul]
        exact T.smul_mem r ha }
  change (J ^ q ≤ I) ↔ _
  rw [← word_span J y hy q, Ideal.span_le]
  constructor
  · intro h l hl
    change (l.map fun i => (y i).val).prod ∈ I
    exact h ⟨l, hl, rfl⟩
  · intro h
    rintro a ⟨l, hl, rfl⟩
    exact h l hl

theorem annihilator (J : Ideal R) (y : ι → J) (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (q : ℕ) (v : V) :
    (∀ a ∈ J^q, a • v = (0 : V)) ↔
    ∀ l : List ι, l.length = q → (l.map fun i => (y i).val).prod • v = (0 : V) := by
  simpa only [Submodule.mem_bot] using
    (word_mem_iff J y hy q v (⊥ : Submodule R V))

theorem spanning (J : Ideal R) (y : ι → J) (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (t : ℕ) (S : Submodule k V)
    (h : ∀ (l : List ι), l.length = t → ∀ v : V, (l.map fun i => (y i).val).prod • v ∈ S) :
    ∀ v ∈ J^t • (⊤ : Submodule R V), v ∈ S := by
  let T : Submodule R V :=
    { carrier := {z : V | ∀ r : R, r • z ∈ S}
      zero_mem' := by
        intro r
        rw [smul_zero]
        exact S.zero_mem
      add_mem' := by
        intro x z hx hz r
        rw [smul_add]
        exact S.add_mem (hx r) (hz r)
      smul_mem' := by
        intro a z hz r
        rw [← mul_smul]
        exact hz (r * a) }
  have hT : J ^ t • (⊤ : Submodule R V) ≤ T := by
    refine Submodule.smul_le.mpr ?_
    intro a ha v _
    refine (word_mem_iff J y hy t v T).mpr ?_ a ha
    intro l hl r
    rw [← mul_smul, mul_comm, mul_smul]
    exact h l hl (r • v)
  intro v hv
  have hv' : ∀ r : R, r • v ∈ S := hT hv
  simpa only [one_smul] using hv' 1

end RankCriteria.WordIdeal

end
