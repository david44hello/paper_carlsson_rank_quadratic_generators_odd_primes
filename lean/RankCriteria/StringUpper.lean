-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Joint

@[expose] public section
noncomputable section

namespace RankCriteria.StringUpper

open Module

open Joint
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

theorem bound (A : Submodule k (End k T))
    (hc : ∀ a b : A, Commute a.val b.val) (hn : ∀ a : A, IsNilpotent a.val)
    (t : T) (ht : t ≠ 0) (φ : Dual k T) :
    finrank k (LinearMap.range (joint A t φ)) + 1 ≤ finrank k T := by
  let B : Submodule k (End k T) :=
    A ⊔ Submodule.span k ({1} : Set (End k T))
  have hAB : A ≤ B := le_sup_left
  have h1 : (1 : End k T) ∈ B := by
    have hle : Submodule.span k ({1} : Set (End k T)) ≤ B := le_sup_right
    exact hle (Submodule.subset_span (Set.mem_singleton _))
  have hsplit : ∀ b : B, ∃ (a : A) (c : k),
      b.val = a.val + c • (1 : End k T) := by
    intro b
    obtain ⟨x, hx, y, hy, h⟩ := Submodule.mem_sup.mp b.property
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨⟨x, hx⟩, c, h.symm⟩
  have hone : ∀ v : T, (1 : End k T) v = v := fun _ => rfl
  have hcomm : ∀ a b : B, Commute a.val b.val := by
    intro a b
    obtain ⟨x, c, hx⟩ := hsplit a
    obtain ⟨y, d, hy⟩ := hsplit b
    change a.val * b.val = b.val * a.val
    apply LinearMap.ext
    intro v
    change a.val (b.val v) = b.val (a.val v)
    rw [hx, hy]
    have hxy : x.val (y.val v) = y.val (x.val v) :=
      congrArg (fun f : End k T => f v) (hc x y).eq
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hone, map_add,
      map_smul, smul_add]
    rw [hxy, smul_comm c d v]
    abel
  have hlt : LinearMap.range (joint A t φ) <
      LinearMap.range (joint B t φ) := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro p ⟨a, rfl⟩
      exact ⟨⟨a.val, hAB a.property⟩, rfl⟩
    · intro heq
      let u : B := ⟨1, h1⟩
      have hu : joint B t φ u ∈ LinearMap.range (joint A t φ) := by
        rw [heq]
        exact ⟨u, rfl⟩
      obtain ⟨a, ha⟩ := hu
      have hat : a.val t = t := congrArg Prod.fst ha
      obtain ⟨n, hn'⟩ := hn a
      have hpow : ∀ m : ℕ, (a.val ^ m) t = t := by
        intro m
        induction m with
        | zero => simp only [pow_zero, hone]
        | succ m ih =>
          rw [pow_succ]
          change (a.val ^ m) (a.val t) = t
          rw [hat, ih]
      have hzero := (hpow n).symm
      rw [hn'] at hzero
      exact ht hzero
  exact le_trans
    (Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hlt))
    (Joint.joint_finrank_le B hcomm t φ)

end RankCriteria.StringUpper

end
