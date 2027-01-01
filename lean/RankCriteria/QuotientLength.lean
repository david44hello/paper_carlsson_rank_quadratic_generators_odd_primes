-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.QuotientLength

open Module

variable {k T : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]

private lemma ker_comp_bound (f g : T →ₗ[k] T) :
    finrank k (LinearMap.ker (f.comp g)) ≤
      finrank k (LinearMap.ker f) + finrank k (LinearMap.ker g) := by
  let S := LinearMap.ker (f.comp g)
  let u : S →ₗ[k] T := g.comp S.subtype
  have hr : LinearMap.range u ≤ LinearMap.ker f := by
    rintro _ ⟨z, rfl⟩
    exact z.property
  have hk : finrank k (LinearMap.ker u) ≤ finrank k (LinearMap.ker g) := by
    let v : LinearMap.ker u →ₗ[k] LinearMap.ker g :=
      (S.subtype.comp (LinearMap.ker u).subtype).codRestrict
        (LinearMap.ker g) (fun z => z.property)
    have hv : Function.Injective v := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker g => (z : T)) hab
    exact LinearMap.finrank_le_finrank_of_injective hv
  change finrank k S ≤ _
  rw [← u.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono hr) hk

theorem length (x : T) (d q : ℕ) (hn : x^q = 0)
    (h : finrank k (T ⧸ LinearMap.range (Algebra.lmul k T x)) ≤ d) :
    finrank k T ≤ d*q := by
  have hker : finrank k (LinearMap.ker (Algebra.lmul k T x)) ≤ d := by
    have hr := LinearMap.finrank_range_add_finrank_ker (Algebra.lmul k T x)
    have hq := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (Algebra.lmul k T x))
    omega
  have hpow : ∀ n : ℕ,
      finrank k (LinearMap.ker (Algebra.lmul k T (x ^ n))) ≤ d * n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, map_one]
      let f : T →ₗ[k] T := LinearMap.id
      change finrank k (LinearMap.ker f) ≤ d * 0
      have hi : Function.Injective f.rangeRestrict := by
        intro a b hab
        exact congrArg (fun z : LinearMap.range f => (z : T)) hab
      have hle := LinearMap.finrank_le_finrank_of_injective hi
      have heq := f.finrank_range_add_finrank_ker
      omega
    | succ n ih =>
      rw [pow_succ, map_mul, Nat.mul_succ]
      exact (ker_comp_bound (Algebra.lmul k T (x ^ n))
        (Algebra.lmul k T x)).trans (Nat.add_le_add ih hker)
  have hlast := hpow q
  rw [hn, map_zero] at hlast
  let v : T →ₗ[k] LinearMap.ker (0 : T →ₗ[k] T) :=
    (LinearMap.id : T →ₗ[k] T).codRestrict
      (LinearMap.ker (0 : T →ₗ[k] T)) (fun _ => LinearMap.mem_ker.mpr rfl)
  have hv : Function.Injective v := by
    intro a b hab
    exact congrArg (fun z : LinearMap.ker (0 : T →ₗ[k] T) => (z : T)) hab
  exact (LinearMap.finrank_le_finrank_of_injective hv).trans hlast

end RankCriteria.QuotientLength

end
