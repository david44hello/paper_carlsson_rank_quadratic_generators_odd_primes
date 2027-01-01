-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordLevel

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicResidue

open Module

open WordLevel
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable {T C : Type*} [CommRing T] [Algebra k T] [CommRing C] [Algebra k C]

theorem span (x : R) (B : L →ₗ[k] R)
    (hR : ∀ z : R, ∃ n, z ∈ level x B n)
    (φ : R →ₐ[k] C) (hp : Function.Surjective φ) (hx : φ x = 0) :
    Submodule.span k (Set.range fun l : List L => (l.map (φ.toLinearMap.comp B)).prod) = ⊤ := by
  let S := Submodule.span k (Set.range fun l : List L => (l.map (φ.toLinearMap.comp B)).prod)
  apply top_unique
  intro c hc
  clear hc
  obtain ⟨r,rfl⟩ := hp c
  obtain ⟨n,hn⟩ := hR r
  change φ r ∈ S
  unfold level at hn
  induction hn using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,a,_,rfl⟩ := hz
    rw [map_mul,map_pow,hx]
    cases a with
    | zero =>
      rw [pow_zero,one_mul,map_list_prod,List.map_map]
      exact Submodule.subset_span ⟨l,rfl⟩
    | succ a => simp
  | zero => rw [map_zero]; exact S.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
  | smul c _ _ h => rw [map_smul]; exact S.smul_mem c h

theorem reduce (x : T) (hx : IsNilpotent x) (ε : ι → T →ₐ[k] k) :
    let J := Ideal.span ({x} : Set T)
    let π := Ideal.Quotient.mkₐ k J
    Function.Surjective π ∧ π x = 0 ∧ (∀ t, π t = 0 → ∃ z, t = x*z) ∧
      ∃ χ : ι → (T ⧸ J) →ₐ[k] k, ∀ i t, χ i (π t) = ε i t := by
  intro J π
  refine ⟨Ideal.Quotient.mk_surjective,Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl x)),fun t ht =>
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht),?_⟩
  have he (i : ι) (z : T) (h : z ∈ J) : ε i z = 0 := by
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul, (hx.map (ε i)).eq_zero,zero_mul]
  exact ⟨fun i => Ideal.Quotient.liftₐ _ (ε i) (he i), fun _ _ => rfl⟩

end RankCriteria.CyclicResidue

end
