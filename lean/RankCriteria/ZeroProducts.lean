-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Radical
public import RankCriteria.Kernel
public import RankCriteria.Polarization
public import RankCriteria.Contraction

@[expose] public section
noncomputable section

namespace RankCriteria.ZeroProducts

open Module

variable {k T D : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    (p : ℕ) [Fact p.Prime] [CharP k p]

/-- For a detected direction in the common product annihilator, every
product from the kernel of the contraction of length at least N/p
annihilates the image of each generator. -/
theorem at_direction (X : D →ₗ[k] End k T)
    (hc : ∀ a b, Commute (X a) (X b)) (hn : ∀ a, IsNilpotent (X a))
    (η : D →ₗ[k] D →ₗ[k] k) (Y : D → End k T)
    (hm : ∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (v : Radical.annihilator X) (hv : η.flip v ≠ 0)
    (l : List {a : D // η a v = 0}) (hl : finrank k T / p ≤ l.length) (b : D) :
    (l.map fun a => X a.val).prod * X b = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, η a v ≠ 0 := by
    by_contra! h
    exact hv (LinearMap.ext h)
  let u := (η a v)⁻¹ • a
  have hd : η u v = 1 := by simp [u, map_smul, ha]
  have hz := (hc u v).eq.trans (v.property u)
  ext t
  exact Kernel.kill_kernel p X Y (fun a b => η a b) u v hc hn hm hd hz l hl (X b t)
    (DFunLike.congr_fun (v.property b) t)

/-- Two independent contractions and N/p below the characteristic
force the product of any N/p + 1 generators to vanish. -/
theorem all_words (X : D →ₗ[k] End k T)
    (hc : ∀ a b, Commute (X a) (X b)) (hn : ∀ a, IsNilpotent (X a))
    (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (hm : ∀ η ∈ A, ∃ Y : D → End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (ha : 2 ≤ finrank k (support X A)) (hq : finrank k T / p < p)
    (l : List D) (hl : l.length = finrank k T / p) (b : D) :
    (l.map X).prod * X b = 0 := by
  ext t
  refine Polarization.polarize p _ hq X hc (X b t) ?_ l hl
  intro a
  let B : A →ₗ[k] Radical.annihilator X →ₗ[k] Dual k D := contractions X A
  have find : ∃ η v, B η v ≠ 0 ∧ B η v a = 0 := by
    exact Contraction.exists_contraction (k := k) (V := ↥A) (W := ↥(Radical.annihilator X))
      (D := D) B ha a
  obtain ⟨η, v, hv, hz⟩ := find
  obtain ⟨Y, hY⟩ := hm η η.property
  let w : {a : D // η.val a v = 0} := ⟨a, hz⟩
  have hit := at_direction p X hc hn η Y hY v hv (List.replicate (finrank k T / p) w)
    (by simp) b
  simpa [List.map_replicate, List.prod_replicate, w] using DFunLike.congr_fun hit t

end RankCriteria.ZeroProducts

end
