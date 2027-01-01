-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordChange

@[expose] public section
noncomputable section

namespace RankCriteria.DividedGenerate

open Module

open Division WordChange
variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]

private lemma list_prod_mem_pow (J : Ideal R) (l : List J) :
    (l.map Subtype.val).prod ∈ J ^ l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Ideal.mul_mem_mul y.property ih

theorem generate (J : Ideal R) (t q : ℕ) (x : J)
    (B : J →ₗ[R] End R (T J q (layer J V t))) (hB : Divides J q (layer J V t) x B)
    (S : Submodule k (T J q (layer J V t)))
    (hinput : (input J q V t x).restrictScalars k ≤ S)
    (l : List J) (hl : l.length = t)
    (hs : ∀ y ∈ l, ∀ z ∈ S, B y z ∈ S)
    (v : V) (hv : (l.map Subtype.val).prod • v ∈ J ^ t • (⊤ : Submodule R V)) :
    proj J q (layer J V t) ⟨_,hv⟩ ∈ S := by
  have aux : ∀ (a : List J) (m : ℕ), m + a.length = t →
      (∀ y ∈ a, ∀ z ∈ S, B y z ∈ S) →
      ∀ w : layer J V t, w.val = (x.val ^ m * (a.map Subtype.val).prod) • v →
        proj J q (layer J V t) w ∈ S := by
    intro a
    induction a with
    | nil =>
      intro m hm _ w hw
      have hmt : m = t := by simpa using hm
      refine hinput ?_
      change proj J q (layer J V t) w ∈ input J q V t x
      unfold input
      refine ⟨w, ?_, rfl⟩
      change w.val ∈ LinearMap.range (mulBy V (x.val ^ t))
      refine ⟨v, ?_⟩
      change x.val ^ t • v = w.val
      simpa only [hmt, List.map_nil, List.prod_nil, mul_one] using hw.symm
    | cons y a ih =>
      intro m hm ha w hw
      have hm' : (m + 1) + a.length = t := by
        rw [List.length_cons] at hm
        omega
      have hp : x.val ^ (m + 1) * (a.map Subtype.val).prod ∈ J ^ t := by
        rw [← hm', pow_add J (m + 1) a.length]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow x.property (m + 1))
          (list_prod_mem_pow J a)
      let w' : layer J V t :=
        ⟨(x.val ^ (m + 1) * (a.map Subtype.val).prod) • v,
          Submodule.smul_mem_smul hp (by simp)⟩
      have hw' : proj J q (layer J V t) w' ∈ S :=
        ih (m + 1) hm' (fun s h => ha s (List.mem_cons.mpr (Or.inr h))) w' rfl
      have heq : x.val • w = y.val • w' := by
        apply Subtype.ext
        change x.val • w.val =
          y.val • ((x.val ^ (m + 1) * (a.map Subtype.val).prod) • v)
        rw [hw, List.map_cons, List.prod_cons, ← mul_smul, ← mul_smul, pow_succ]
        apply congrArg (fun r : R => r • v)
        ring
      rw [← hB y w' w heq]
      exact ha y (by simp) _ hw'
  exact aux l 0 (by simpa using hl) hs ⟨_, hv⟩ (by simp)

end RankCriteria.DividedGenerate

end
