-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Planes

@[expose] public section
noncomputable section

namespace RankCriteria.PolyImage

open Module

open Planes
variable {k R T : Type*} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]

private theorem split_prod {α : Type*} {I : Ideal R} (z : α → I)
    (s : Multiset α) :
    ∀ i j : ℕ, s.card = i + j →
      ∃ a b : R, a ∈ I^i ∧ b ∈ I^j ∧
        (s.map (fun x => (z x).val)).prod = a * b := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i j h
    rw [Multiset.card_zero] at h
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i
    subst j
    exact ⟨1, 1, by simp, by simp, by simp⟩
  | @cons x s ih =>
    intro i j h
    rw [Multiset.card_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨a, b, ha, hb, hab⟩ := ih 0 j (by omega)
        refine ⟨a, (z x).val * b, ha, ?_, ?_⟩
        · rw [pow_succ']
          exact Ideal.mul_mem_mul (z x).property hb
        · rw [Multiset.map_cons, Multiset.prod_cons, hab, mul_left_comm]
    | succ i =>
      obtain ⟨a, b, ha, hb, hab⟩ := ih i j (by omega)
      refine ⟨(z x).val * a, b, ?_, hb, ?_⟩
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (z x).property ha
      · rw [Multiset.map_cons, Multiset.prod_cons, hab, mul_assoc]

private theorem mon_append_replicate {c n : ℕ} {I : Ideal R}
    (z : Fin (c+1) → I) (b : Sym (Fin (c+1)) n) (m : ℕ) :
    mon z (Sym.append b (Sym.replicate m 0)) =
      (z 0).val ^ m * mon z b := by
  unfold mon
  change (((b : Multiset (Fin (c+1))) + Multiset.replicate m 0).map
    (fun x => (z x).val)).prod = _
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, mul_comm]

private def polyAction : R →ₗ[k] End k T where
  toFun r := (Algebra.lsmul k R T r).restrictScalars k
  map_add' a b := by
    apply LinearMap.ext
    intro t
    change (a + b) • t = a • t + b • t
    exact add_smul a b t
  map_smul' a r := by
    apply LinearMap.ext
    intro t
    change (a • r) • t = a • (r • t)
    exact smul_assoc a r t

private theorem card_le_finrank_of_action {ι : Type*} [Fintype ι]
    (u : ι → R) (hu : LinearIndependent k u)
    (P : Submodule k (End k T))
    (hp : ∀ x, polyAction (k := k) (T := T) (u x) ∈ P) :
    Fintype.card ι ≤ finrank k P := by
  let ρ : R →ₗ[k] End k T := polyAction
  have hinj : Function.Injective ρ := by
    intro a b h
    exact FaithfulSMul.eq_of_smul_eq_smul fun t : T =>
      congrArg (fun f : End k T => f t) h
  let v : ι → P := fun x => ⟨ρ (u x), hp x⟩
  have hv : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro s g hg x hx
    refine (linearIndependent_iff'.mp hu) s g ?_ x hx
    apply hinj
    have he := congrArg P.subtype hg
    simp only [map_sum, map_smul, map_zero] at he ⊢
    exact he
  exact hv.fintype_card_le_finrank

theorem lower {c : ℕ} (I : Ideal R) (i j m : ℕ)
    (z : Fin (c+1) → I)
    (htop : LinearIndependent k (fun b : Sym (Fin (c+1)) (i+j+m) => mon z b))
    (F : ↥(I^i) →ₗ[k] ↥(I^j) →ₗ[k] End k T)
    (hF : ∀ a b t, F a b t = ((z 0).val^m * (a.val * b.val)) • t) :
    (c+(i+j)).choose (i+j) ≤ width F := by
  let pad : Sym (Fin (c+1)) (i+j) → Sym (Fin (c+1)) (i+j+m) :=
    fun b => Sym.append b (Sym.replicate m 0)
  have hpad : Function.Injective pad := by
    intro a b h
    simpa only [pad, Sym.append_inj_left] using h
  have hcard : Fintype.card (Sym (Fin (c+1)) (i+j)) =
      (c+(i+j)).choose (i+j) := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1 <;> omega
  rw [← hcard]
  unfold width
  refine card_le_finrank_of_action (fun b => mon z (pad b))
    (htop.comp pad hpad) (plane F) ?_
  intro b
  obtain ⟨a, d, ha, hd, had⟩ :=
    split_prod z (b : Multiset (Fin (c+1))) i j b.2
  change mon z b = a * d at had
  have hm : mon z (pad b) = (z 0).val ^ m * mon z b :=
    mon_append_replicate z b m
  unfold plane
  apply Submodule.subset_span
  refine ⟨⟨a, ha⟩, ⟨d, hd⟩, ?_⟩
  apply LinearMap.ext
  intro t
  rw [hF]
  change ((z 0).val ^ m * (a * d)) • t = mon z (pad b) • t
  rw [hm, had]

end RankCriteria.PolyImage

end
