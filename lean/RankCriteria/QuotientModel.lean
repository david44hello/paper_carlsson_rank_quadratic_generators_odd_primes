-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Observable

@[expose] public section
noncomputable section

namespace RankCriteria.QuotientModel

open Module

open Division
variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
variable {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k V] [FiniteDimensional k M]

/-- The chosen shortening identifies the intrinsic quotient with its
observable quotient. The identification intertwines every division. -/
theorem identify (J : Ideal R) (y : ι → J) (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (x : J) (hx : Generates J V x) (hn : IsNilpotent x.val)
    (q : ℕ) (hq : finrank k (V ⧸ (J • (⊤ : Submodule R V))) + 1 ≤ q)
    (ρ : V →ₗ[k] M) (hr : Function.Surjective ρ) (X : End k M)
    (hX : ∀ v, X (ρ v) = ρ (x.val • v))
    (B : ι → End k M) (hc : ∀ i, Commute X (B i)) (f : M →ₗ[k] V)
    (hf : ∀ l : List ι, l.length ≤ q → ∀ v,
      f ((l.map B).prod (ρ v)) =
        (x.val ^ (q-l.length) * (l.map fun i => (y i).val).prod) • v) :
    let N := LinearMap.ker (readings B f)
    ∃ e : T J q V ≃ₗ[k] (M ⧸ N),
      (∀ v, e (proj J q V v) = N.mkQ (ρ v)) ∧
      ∀ (C : J →ₗ[R] End R (T J q V)), Divides J q V x C →
        ∀ i v, e (C (y i) (proj J q V v)) = N.mkQ (B i (ρ v)) := by
  obtain ⟨hann,hdiv⟩ := Observable.intrinsic J y hy x hx hn q hq ρ hr X hX B hc f hf
  let N := LinearMap.ker (readings B f)
  let P := denominator J q V
  let Q := N.mkQ.comp ρ
  have hker (v : V) : Q v = 0 ↔ v ∈ P := by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change ρ v ∈ LinearMap.ker (readings B f) ↔ _
    rw [LinearMap.mem_ker, ← hann, funext_iff]
    rfl
  let E : T J q V →ₗ[k] M ⧸ N :=
    (P.restrictScalars k).liftQ Q (fun v hv => LinearMap.mem_ker.mpr ((hker v).mpr hv))
  have he (v : V) : E (proj J q V v) = N.mkQ (ρ v) := rfl
  have hρ : Function.Surjective (proj J q V) := Submodule.mkQ_surjective _
  have hi : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨v,rfl⟩ := hρ z
    exact (Submodule.Quotient.mk_eq_zero P).mpr ((hker v).mp hz)
  have hs : Function.Surjective E := by
    intro z
    obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective N z
    obtain ⟨v,rfl⟩ := hr m
    exact ⟨proj J q V v, he v⟩
  refine ⟨LinearEquiv.ofBijective E ⟨hi,hs⟩,he,?_⟩
  intro C hC i v
  have hm : (y i).val • v ∈ LinearMap.range (mulBy V x.val) := by
    rw [show LinearMap.range (mulBy V x.val) = J • (⊤ : Submodule R V) from hx]
    exact Submodule.smul_mem_smul (y i).property (by simp)
  obtain ⟨w, hw⟩ := hm
  rw [hC (y i) v w hw]
  change E (proj J q V w) = N.mkQ (B i (ρ v))
  rw [he, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  apply LinearMap.mem_ker.mpr
  funext l
  change f ((l.map B).prod (ρ w - B i (ρ v))) = 0
  rw [map_sub,map_sub,hdiv i v w hw l,sub_self]

end RankCriteria.QuotientModel

end
