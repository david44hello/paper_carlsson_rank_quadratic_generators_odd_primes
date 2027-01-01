-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CupData

@[expose] public section
noncomputable section

namespace RankCriteria.CupCap

open Module

open CupData Weight
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ}

theorem capped (v : Monomial m n → V) (mul : Monomial m n → End k V)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → mul x (v y) = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ t : k, t ≠ 0 ∧ mul x (v y) = t • v (joinWord x y))
    (c : Monomial m n → ℕ)
    (hc : ∀ x y : Monomial m n, Disjoint x.1 y.1 → c (joinWord x y) = c x + c y)
    (a : Fin n → ℕ)
    (hs : ∀ i j, c (pureEven m i 1) < c (pureEven m j (a j + 1)))
    (hp : ∀ i, v (pureEven m i (a i + 1)) ∈
      Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)))
    (x : Monomial m n) (hx : keep k v c x) : ∀ i, x.2 i ≤ a i := by
  intro i
  by_contra hi
  have hlt : a i + 1 ≤ x.2 i := by omega
  let p : Monomial m n := pureEven m i (a i + 1)
  let r : Monomial m n := (x.1, x.2 - p.2)
  have hjoin : joinWord r p = x := by
    apply Prod.ext
    · change x.1 ∪ (∅ : Finset (Fin m)) = x.1
      simp
    · funext j
      change x.2 j - p.2 j + p.2 j = x.2 j
      apply Nat.sub_add_cancel
      by_cases hj : j = i
      · subst j
        simpa [p, pureEven] using hlt
      · simp [p, pureEven, hj]
  have hd : Disjoint r.1 p.1 := by
    simp [p, pureEven]
  have hcx : c x = c r + c p := by
    calc
      c x = c (joinWord r p) := congrArg c hjoin.symm
      _ = c r + c p := hc r p hd
  let S : Submodule k V :=
    Submodule.span k {z | ∃ y, c y < c x ∧ z = v y}
  have hmap :
      Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)) ≤
        S.comap (mul r) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    change mul r (v (pureEven m j 1)) ∈ S
    have hdj : Disjoint r.1 (pureEven m j 1).1 := by
      simp [pureEven]
    obtain ⟨t, _, ht⟩ := hprod r (pureEven m j 1) hdj
    rw [ht]
    apply S.smul_mem
    apply Submodule.subset_span
    refine ⟨joinWord r (pureEven m j 1), ?_, rfl⟩
    rw [hc r (pureEven m j 1) hdj, hcx]
    have hsmall : c (pureEven m j 1) < c p := hs j i
    omega
  have hmem : v p ∈ S.comap (mul r) := hmap (hp i)
  change mul r (v p) ∈ S at hmem
  obtain ⟨t, ht, hmul⟩ := hprod r p hd
  rw [hmul, hjoin] at hmem
  have hcancel := S.smul_mem t⁻¹ hmem
  rw [smul_smul, inv_mul_cancel₀ ht, one_smul] at hcancel
  exact hx hcancel

end RankCriteria.CupCap

end
