-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicAction

@[expose] public section
noncomputable section

namespace RankCriteria.ReducedAction

open Module

open CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [FiniteDimensional k V]

theorem reduce (x : R) :
    let X := action k (V := V) x
    let S := LinearMap.range X
    let M := V ⧸ S
    finrank k M = finrank k (LinearMap.ker X) ∧
    ∃ F : R →ₐ[k] End k M, ∀ r v, F r (S.mkQ v) = S.mkQ (r • v) := by
  intro X S M
  constructor
  · have hq : finrank k M + finrank k S = finrank k V :=
      S.finrank_quotient_add_finrank
    have hx : finrank k S + finrank k (LinearMap.ker X) = finrank k V :=
      X.finrank_range_add_finrank_ker
    omega
  · have hinv (r : R) : S ≤ S.comap (action k (V := V) r) := by
      rintro _ ⟨v, rfl⟩
      change r • (x • v) ∈ LinearMap.range X
      refine ⟨r • v, ?_⟩
      change x • (r • v) = r • (x • v)
      rw [← mul_smul, mul_comm, mul_smul]
    let f : R → End k M :=
      fun r => S.mapQ S (action k (V := V) r) (hinv r)
    have hf (r : R) (v : V) : f r (S.mkQ v) = S.mkQ (r • v) := by
      rfl
    have hext (g h : End k M)
        (e : ∀ v : V, g (S.mkQ v) = h (S.mkQ v)) : g = h := by
      apply LinearMap.ext
      intro z
      obtain ⟨v, rfl⟩ := S.mkQ_surjective z
      exact e v
    let F : R →ₐ[k] End k M :=
      { toFun := f
        map_zero' := by
          apply hext
          intro v
          change f 0 (S.mkQ v) = 0
          rw [hf, zero_smul, map_zero]
        map_one' := by
          apply hext
          intro v
          change f 1 (S.mkQ v) = S.mkQ v
          rw [hf, one_smul]
        map_add' := by
          intro a b
          apply hext
          intro v
          change f (a + b) (S.mkQ v) =
            f a (S.mkQ v) + f b (S.mkQ v)
          simp only [hf, add_smul, map_add]
        map_mul' := by
          intro a b
          apply hext
          intro v
          change f (a * b) (S.mkQ v) = f a (f b (S.mkQ v))
          simp only [hf, mul_smul]
        commutes' := by
          intro c
          apply hext
          intro v
          have hR : algebraMap k R c = c • (1 : R) := by
            rw [Algebra.smul_def, mul_one]
          have hM : algebraMap k (End k M) c = c • (1 : End k M) := by
            rw [Algebra.smul_def, mul_one]
          rw [hM]
          change f (algebraMap k R c) (S.mkQ v) = c • S.mkQ v
          rw [hf, hR, smul_assoc, one_smul, map_smul] }
    exact ⟨F, hf⟩

end RankCriteria.ReducedAction

end
