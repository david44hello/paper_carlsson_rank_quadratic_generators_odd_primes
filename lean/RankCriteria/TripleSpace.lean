-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.TripleSpace

open Module

variable {k L Q C : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    [AddCommGroup C] [Module k C]

private theorem exists_adapted_basis (v : L) (hv : v ≠ 0)
    (n : ℕ) (hn : finrank k L = n + 1) :
    ∃ b : Basis (Fin (n + 1)) k L, b 0 = v := by
  let a : Basis (Fin (n + 1)) k L :=
    (finBasis k L).reindex (finCongr hn)
  have hex : ∃ p : Fin (n + 1), a.repr v p ≠ 0 := by
    by_contra! h
    apply hv
    apply a.repr.injective
    rw [map_zero]
    exact Finsupp.ext fun p => h p
  obtain ⟨p, hp⟩ := hex
  let f : Dual k L := a.coord p
  have hfv : f v ≠ 0 := hp
  have hf : f (a p) = 1 := by
    change a.repr (a p) p = 1
    simp
  let T : L →ₗ[k] L := LinearMap.id + f.smulRight (v - a p)
  have hT (x : L) : T x = x + f x • (v - a p) := by
    rfl
  have hcomp (x : L) : f (T x) = f x * f v := by
    rw [hT, map_add, map_smul, map_sub, hf, smul_eq_mul]
    ring
  have hinj : Function.Injective T := by
    intro x y hxy
    have h := congrArg f hxy
    rw [hcomp, hcomp] at h
    have h' : f x = f y := mul_right_cancel₀ hfv h
    rw [hT, hT, h'] at hxy
    exact add_right_cancel hxy
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.injective_iff_surjective]
    exact hinj
  let E : L ≃ₗ[k] L := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
  have hep : E (a p) = v := by
    change T (a p) = v
    rw [hT, hf, one_smul]
    abel
  refine ⟨(a.map E).reindex (Equiv.swap p 0), ?_⟩
  simpa [Basis.reindex_apply, Basis.map_apply] using hep

/-- Choose an adapted basis and identify the codomain with the domain
using the invertible map. The triple equations then have standard coordinates. -/
theorem adapt (Z : L →ₗ[k] Q →ₗ[k] C)
    (htr : ∀ f : Dual k L, ∃ P : C →ₗ[k] Q, ∀ v w,
      (Z w).comp (P.comp (Z v)) - (Z v).comp (P.comp (Z w)) =
        f v • Z w - f w • Z v)
    (v : L) (hv : v ≠ 0) (e : Q ≃ₗ[k] C) (he : e.toLinearMap = Z v)
    (n : ℕ) (hn : finrank k L = n + 1) :
    ∃ (Z' : Fin (n + 1) → End k Q) (P' : Fin n → End k Q),
      IsUnit (Z' 0) ∧ ∀ (i : Fin n) (j l : Fin (n + 1)),
      Z' j * P' i * Z' l - Z' l * P' i * Z' j =
        (if i.succ = l then Z' j else 0) - (if i.succ = j then Z' l else 0) := by
  obtain ⟨b, hb⟩ := exists_adapted_basis (k := k) v hv n hn
  choose P hP using fun i : Fin n => htr (b.coord i.succ)
  let Z' : Fin (n + 1) → End k Q :=
    fun j => e.symm.toLinearMap.comp (Z (b j))
  let P' : Fin n → End k Q :=
    fun i => (P i).comp e.toLinearMap
  refine ⟨Z', P', ?_, ?_⟩
  · have hzero : Z' 0 = 1 := by
      ext x
      simp [Z', hb, ← he]
    rw [hzero]
    exact isUnit_one
  · intro i j l
    have hc (t : Fin (n + 1)) :
        b.coord i.succ (b t) = if i.succ = t then 1 else 0 := by
      change b.repr (b t) i.succ = _
      simp [Finsupp.single_apply, eq_comm]
    ext x
    have h := congrArg (fun g : Q →ₗ[k] C => e.symm (g x))
      (hP i (b l) (b j))
    rw [hc l, hc j] at h
    split_ifs at h ⊢ <;>
      simpa [Z', P', Module.End.mul_apply] using h

end RankCriteria.TripleSpace

end
