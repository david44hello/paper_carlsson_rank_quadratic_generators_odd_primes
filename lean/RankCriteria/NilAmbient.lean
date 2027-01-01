-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.NilAmbient

open Module

universe u v
variable {k : Type u} {T : Type v} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private theorem commute_adjoin {s : Set (End k T)} {x : End k T}
    (h : ∀ y ∈ s, Commute y x) (y : End k T)
    (hy : y ∈ Algebra.adjoin k s) : Commute y x := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap r => exact Algebra.commutes r x
  | add y z _ _ hy hz => exact hy.add_left hz
  | mul y z _ _ hy hz => exact hy.mul_left hz

private theorem ker_image_bound {A : Type*} [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] (b : ℕ) (N : Submodule k (End k T))
    (f : N →ₗ[k] A) (hd : (b+1) * finrank k A ≤ finrank k T) :
    finrank k N ≤ finrank k ((LinearMap.ker f).map N.subtype) +
      finrank k T / (b+1) := by
  have hr : finrank k (LinearMap.range f) ≤ finrank k T / (b+1) := by
    refine le_trans (Submodule.finrank_le (LinearMap.range f)) ?_
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos b), Nat.mul_comm]
    exact hd
  let e : LinearMap.ker f ≃ₗ[k] (LinearMap.ker f).map N.subtype :=
    (LinearMap.ker f).equivMapOfInjective N.subtype N.subtype_injective
  calc
    finrank k N = finrank k (LinearMap.ker f) +
        finrank k (LinearMap.range f) := by
      rw [Nat.add_comm]
      exact (LinearMap.finrank_range_add_finrank_ker f).symm
    _ ≤ finrank k ((LinearMap.ker f).map N.subtype) +
        finrank k T / (b+1) :=
      Nat.add_le_add (le_of_eq e.finrank_eq) hr

private theorem list_prod_of_cut {A : Type*} [CommRing A] [Algebra k A]
    (ρ : A →ₐ[k] End k T) {I : Ideal A} {U : Submodule k A}
    {H : Submodule k (End k T)} {n : ℕ}
    (hlift : ∀ x ∈ H, ∃ a : A, a ∈ I ∧ a ∈ U ∧ ρ a = x)
    (hprod : ∀ z : Fin n → A, (∀ i, z i ∈ I) → (∀ i, z i ∈ U) →
      (∏ i, z i) = 0)
    (l : List (End k T)) (hlen : l.length = n)
    (hl : ∀ x ∈ l, x ∈ H) : l.prod = 0 := by
  subst n
  have hget : ∀ i : Fin l.length, ∃ a : A,
      a ∈ I ∧ a ∈ U ∧ ρ a = l.get i := by
    intro i
    exact hlift (l.get i) (hl _ (List.get_mem l i))
  choose z hz using hget
  have hmap : (List.ofFn z).map ρ = l := by
    rw [List.map_ofFn]
    have he : (fun i => ρ (z i)) = l.get :=
      funext fun i => (hz i).2.2
    exact (congrArg List.ofFn he).trans (List.ofFn_get l)
  have hzero : (∏ i, z i) = 0 :=
    hprod z (fun i => (hz i).1) (fun i => (hz i).2.1)
  calc
    l.prod = ((List.ofFn z).map ρ).prod := congrArg List.prod hmap.symm
    _ = ρ (List.ofFn z).prod := (map_list_prod ρ _).symm
    _ = 0 := by rw [List.prod_ofFn, hzero, map_zero]

/-- Reduce a commuting nilpotent space to the nilradical of its
commutative algebra of operators. -/
theorem reduce (b : ℕ) (N : Submodule k (End k T))
    (hc : ∀ x ∈ N, ∀ y ∈ N, Commute x y) (hn : ∀ x ∈ N, IsNilpotent x)
    (hcut : ∀ (A : Type (max u v)) [CommRing A] [Algebra k A] [FiniteDimensional k A]
      (ρ : A →ₐ[k] End k T), Function.Injective ρ →
      ∀ (I : Ideal A), (∀ x ∈ I, IsNilpotent x) →
      ∃ U : Submodule k A, (b+1) * finrank k (A ⧸ U) ≤ finrank k T ∧
      ∀ z : Fin (2*b+2) → A, (∀ i, z i ∈ I) → (∀ i, z i ∈ U) → (∏ i, z i) = 0) :
    ∃ H : Submodule k (End k T), H ≤ N ∧
      finrank k N ≤ finrank k H + finrank k T / (b+1) ∧
      ∀ l : List (End k T), l.length = 2*b+2 → (∀ x ∈ l, x ∈ H) → l.prod = 0 := by
  let S := Algebra.adjoin k (N : Set (End k T))
  have hS : ∀ x y : S, x * y = y * x := by
    intro x y
    apply Subtype.ext
    change Commute x.val y.val
    refine commute_adjoin (s := (N : Set (End k T))) ?_ x.val x.property
    intro z hz
    exact (commute_adjoin (s := (N : Set (End k T))) (x := z)
      (fun w hw => hc w hw z hz) y.val y.property).symm
  letI : CommRing S := { (inferInstance : Ring S) with mul_comm := hS }
  let A := ULift.{u} ↥S
  let ρ : A →ₐ[k] End k T :=
    { toFun := fun a => a.down.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hρ : Function.Injective ρ := by
    rintro ⟨x⟩ ⟨y⟩ h
    have hxy : x = y := Subtype.ext h
    exact congrArg (fun z : S => (ULift.up z : A)) hxy
  letI : FiniteDimensional k A :=
    FiniteDimensional.of_injective ρ.toLinearMap hρ
  have hNS : (N : Set (End k T)) ⊆ S := Algebra.subset_adjoin
  let j : N →ₗ[k] A :=
    { toFun := fun x => ULift.up (⟨x.val, hNS x.property⟩ : S)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : ∀ x : N, ρ (j x) = x.val := fun _ => rfl
  have hjnil : ∀ x : N, j x ∈ nilradical A := by
    intro x
    rw [mem_nilradical]
    obtain ⟨n, hn'⟩ := hn x.val x.property
    refine ⟨n, hρ ?_⟩
    rw [map_pow, map_zero, hj]
    exact hn'
  have hnil : ∀ x ∈ nilradical A, IsNilpotent x := by
    intro x hx
    simpa only [mem_nilradical] using hx
  obtain ⟨U, hdim, hprod⟩ := hcut A ρ hρ (nilradical A) hnil
  let f : N →ₗ[k] (A ⧸ U) := U.mkQ.comp j
  let H : Submodule k (End k T) := (LinearMap.ker f).map N.subtype
  refine ⟨H, ?_, ker_image_bound b N f hdim, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
    exact y.property
  · have hlift : ∀ x ∈ H, ∃ a : A,
        a ∈ nilradical A ∧ a ∈ U ∧ ρ a = x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      refine ⟨j y, hjnil y, ?_, hj y⟩
      have hfy : f y = 0 := LinearMap.mem_ker.mp hy
      rw [← Submodule.ker_mkQ U]
      exact LinearMap.mem_ker.mpr hfy
    exact list_prod_of_cut ρ hlift hprod

end RankCriteria.NilAmbient

end
