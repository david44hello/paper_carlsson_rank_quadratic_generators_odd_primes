-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Division
public import RankCriteria.ShortWords
public import RankCriteria.ShortQuotient
public import RankCriteria.WordIdeal

@[expose] public section
noncomputable section

namespace RankCriteria.Observable

open Module

open Division
variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
variable {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k V] [FiniteDimensional k M]

/-- The zero readings, taken over all words, are exactly the annihilator of
the ideal power. On the same readings the divided action is intrinsic. -/
theorem intrinsic (J : Ideal R) (y : ι → J) (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (x : J) (hx : Generates J V x) (hn : IsNilpotent x.val)
    (q : ℕ) (hq : finrank k (V ⧸ (J • (⊤ : Submodule R V))) + 1 ≤ q)
    (ρ : V →ₗ[k] M) (hr : Function.Surjective ρ) (X : End k M)
    (hX : ∀ v, X (ρ v) = ρ (x.val • v))
    (B : ι → End k M) (hc : ∀ i, Commute X (B i)) (f : M →ₗ[k] V)
    (hf : ∀ l : List ι, l.length ≤ q → ∀ v,
      f ((l.map B).prod (ρ v)) =
        (x.val ^ (q-l.length) * (l.map fun i => (y i).val).prod) • v) :
    (∀ v, (∀ l : List ι, f ((l.map B).prod (ρ v)) = 0) ↔
      v ∈ denominator J q V) ∧
    (∀ i v w, x.val • w = (y i).val • v → ∀ l : List ι,
      f ((l.map B).prod (B i (ρ v))) = f ((l.map B).prod (ρ w))) := by
  obtain ⟨hnil,hker⟩ := ShortQuotient.bound J x hx hn ρ hr X hX
  have hbase (v : V) : f (ρ v) = x.val ^ q • v := by
    simpa using hf [] (by simp) v
  have hs (z : M) (hz : f z = 0) : f (X z) = 0 := by
    obtain ⟨v,rfl⟩ := hr z
    rw [hbase] at hz
    rw [hX,hbase,smul_comm, hz,smul_zero]
  have invisible := ShortWords.invisible X hnil B hc f hs q (by omega)
  constructor
  · intro v
    rw [denominator, Submodule.mem_iInf]
    constructor
    · intro he a
      have h := (WordIdeal.annihilator J y hy q v).mpr (by
        intro l hl
        have hv := he l
        rw [hf l hl.le,hl,Nat.sub_self,pow_zero,one_mul] at hv
        exact hv)
      exact h a.val a.property
    · intro ha
      apply invisible
      intro l hl
      have hm : (l.map fun i => (y i).val).prod ∈ J ^ l.length := by
        clear hl
        induction l with
        | nil => simp
        | cons i l ih =>
          rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
          exact Ideal.mul_mem_mul (y i).property ih
      have hpow : x.val ^ (q - l.length) * (l.map fun i => (y i).val).prod ∈ J ^ q := by
        have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow x.property (q-l.length)) hm
        rw [← pow_add, Nat.sub_add_cancel hl.le] at h
        exact h
      rw [hf l hl.le]
      exact ha ⟨_,hpow⟩
  · intro i v w he l
    have all := invisible (B i (ρ v) - ρ w) (by
      intro m hm
      rw [map_sub,map_sub,sub_eq_zero]
      have hleft := hf (m ++ [i]) (by simp; omega) v
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        Module.End.mul_apply, List.length_append, List.length_singleton,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at hleft
      rw [hleft,hf m hm.le, ← mul_assoc, mul_smul, ← he, ← mul_smul]
      congr 1
      rw [mul_right_comm, ← pow_succ]
      congr 2
      omega) l
    rwa [map_sub,map_sub,sub_eq_zero] at all

end RankCriteria.Observable

end
