-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.DividedLift
public import RankCriteria.DividedGenerate
public import RankCriteria.WordIdeal

@[expose] public section
noncomputable section

namespace RankCriteria.DividedModel

open Module

open Division WordChange
variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
variable [FiniteDimensional k V]

private theorem product_mem (J : Ideal R) (l : List J) :
    (l.map Subtype.val).prod ∈ J ^ l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Ideal.mul_mem_mul y.property ih

/-- Shortening by the annihilator of the (d+1)st ideal power.
The operators are defined even on the entire ideal. -/
theorem construct (J : Ideal R) (y : ι → J) (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (x : J) (t : ℕ)
    (hx : Generates J (layer J V t) x) (hnx : IsNilpotent x.val)
    (d : ℕ) (hd : finrank k (layer J V t ⧸ (J • (⊤ : Submodule R (layer J V t)))) = d) :
    let W := layer J V t
    let Q := T J (d+1) W
    let ρ := proj J (d+1) W
    Function.Surjective ρ ∧ (∀ w, ρ w = 0 → x.val ^ (d+1) • w = 0) ∧
    ∃ B : J →ₗ[R] End R Q,
      Divides J (d+1) W x B ∧ B x = 1 ∧
      (∀ s r : J, Commute (B s) (B r)) ∧
      (∀ s : J, ∀ w, ρ (s.val • w) = x.val • (B s (ρ w))) ∧
      (∀ S : Submodule k Q, (input J (d+1) V t x).restrictScalars k ≤ S →
        (∀ i, ∀ z ∈ S, B (y i) z ∈ S) → S = ⊤) ∧
      ∀ a : ℕ, d+1 ≤ a →
        ∃ ψ : Q →ₗ[R] W, (∀ w, ψ (ρ w) = x.val ^ a • w) ∧
          ∀ l : List J, l.length ≤ a → ∀ w : W,
            ψ ((l.map B).prod (ρ w)) =
              (x.val ^ (a-l.length) * (l.map Subtype.val).prod) • w := by
  let W := layer J V t
  let ρ := proj J (d+1) W
  haveI : FiniteDimensional k W :=
    Module.Finite.of_injective ((J ^ t • (⊤ : Submodule R V)).subtype.restrictScalars k)
      (Submodule.subtype_injective _)
  obtain ⟨B,C,hB,_,_,hone,hc,_⟩ :=
    DivisionLaw.division_law (W := W) (k := k) J (d+1) x x hx hx hnx hnx (Nat.succ_le_succ hd.le)
  have hρ : Function.Surjective ρ := Submodule.mkQ_surjective _
  refine ⟨hρ, ?_, B, hB, hone, hc, ?_, ?_, DividedLift.recover J (d+1) x hx B hB⟩
  · intro w hw
    obtain ⟨ψ,hψ,_⟩ := DividedLift.recover J (d+1) x hx B hB (d+1) le_rfl
    rw [← hψ,hw,map_zero]
  · intro s w
    rw [← map_smul, ← map_smul, hB s (x.val • w) (s.val • w) (smul_comm _ _ _)]
  · intro S hin hstable
    let U := (S.comap (ρ.restrictScalars k)).map
      ((J ^ t • (⊤ : Submodule R V)).subtype.restrictScalars k)
    have hs : ∀ v ∈ J ^ t • (⊤ : Submodule R V), v ∈ U := by
      apply WordIdeal.spanning J y hy t U
      intro l hl v
      have hlen : (l.map y).length = t := by simpa using hl
      have hv : ((l.map y).map Subtype.val).prod • v ∈ J ^ t • (⊤ : Submodule R V) := by
        have hm := product_mem J (l.map y)
        rw [hlen] at hm
        exact Submodule.smul_mem_smul hm (Submodule.mem_top : v ∈ (⊤ : Submodule R V))
      have hz := DividedGenerate.generate J t (d+1) x B hB S hin (l.map y) hlen (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact hstable i) v hv
      refine ⟨⟨_,hv⟩,hz,?_⟩
      change ((l.map y).map Subtype.val).prod • v = _
      rw [List.map_map]
      rfl
    apply top_unique
    intro z _
    obtain ⟨w,rfl⟩ := hρ z
    obtain ⟨u,hu,he⟩ := hs w.val w.property
    have huw : u = w := Subtype.ext he
    subst u
    exact hu

end RankCriteria.DividedModel

end
