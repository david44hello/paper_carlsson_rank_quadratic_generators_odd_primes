-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.RankJump

@[expose] public section
noncomputable section

namespace RankCriteria.SplitStep

open Module

variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]

theorem step (A C S U : Submodule k T) (hAC : A ≤ C) (hSC : S ≤ C)
    (h1 : ∀ t ∈ S, ∀ v ∈ A, t * v ∈ C) (h2 : ∀ t ∈ S, ∀ v ∈ C, t * v ∈ U)
    (e : ι → T) (he : ∀ i, e i * e i = e i) (hd : ∀ i j, i ≠ j → e i * e j = 0)
    (hproj : ∀ u : T, ∃ v ∈ S, ∀ i, e i * v = e i * u)
    (g u : T) (hg : ∀ i, e i * g = 0) (hu : u*g + ∑ i, e i = 1)
    (hgs : g ∈ S)
    (f : T →ₗ[k] W) (hf : U ≤ LinearMap.ker f) :
    finrank k A + finrank k (S.map
      (LinearMap.pi fun i => f.comp (Algebra.lmul k T (e i)))) ≤ finrank k C := by
  let G : End k T := Algebra.lmul k T g
  let F : T →ₗ[k] (ι → W) :=
    LinearMap.pi fun i => f.comp (Algebra.lmul k T (e i))
  have hzero (v : T) (hv : g * v = 0) (hev : ∀ i, e i * v = 0) :
      v = 0 := by
    calc
      v = (u * g + ∑ i, e i) * v := by rw [hu, one_mul]
      _ = 0 := by
        rw [add_mul, mul_assoc u g v, hv, mul_zero, zero_add, Finset.sum_mul]
        exact Finset.sum_eq_zero fun i _ => hev i
  have hkill (i : ι) (v : T) : e i * G v = 0 := by
    change e i * (g * v) = 0
    rw [← mul_assoc, hg i, zero_mul]
  have hG : A.map G ≤ C := by
    rintro _ ⟨v, hv, rfl⟩
    exact h1 g hgs v hv
  have hs : Disjoint (LinearMap.range G) (LinearMap.ker G) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ hv
    exact hzero (G v) (LinearMap.mem_ker.mp hv) (fun i => hkill i v)
  have hGF : A.map G ≤ LinearMap.ker F := by
    rintro _ ⟨v, _, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change f (e i * G v) = 0
    rw [hkill i v, map_zero]
  have hk : C ⊓ LinearMap.ker G ≤ LinearMap.ker F := by
    intro v hv
    have hgv : g * v = 0 := LinearMap.mem_ker.mp hv.2
    apply LinearMap.mem_ker.mpr
    funext i
    change f (e i * v) = 0
    obtain ⟨t, ht, ht'⟩ := hproj (e i)
    have htv : t * v = e i * v := by
      apply sub_eq_zero.mp
      rw [← sub_mul]
      apply hzero
      · rw [mul_left_comm g (t - e i) v, hgv, mul_zero]
      · intro j
        rw [← mul_assoc, mul_sub, ht' j, sub_self, zero_mul]
    rw [← htv]
    exact LinearMap.mem_ker.mp (hf (h2 t ht v hv.1))
  have hm : S.map F ≤ C.map F := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hSC hv, rfl⟩
  have hdim : finrank k (S.map F) ≤ finrank k (C.map F) :=
    LinearMap.finrank_le_finrank_of_injective
      (Submodule.inclusion_injective hm)
  exact (Nat.add_le_add (le_refl (finrank k A)) hdim).trans
    (RankJump.jump A C hAC G F hG hs hGF hk)

end RankCriteria.SplitStep

end
