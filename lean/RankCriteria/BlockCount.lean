-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.BlockCount

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private theorem restricted_rank_nullity (f : End k T) (S : Submodule k T) :
    finrank k (S.map f) + finrank k ↥(S ⊓ LinearMap.ker f) = finrank k S := by
  let g : S →ₗ[k] T := f.comp S.subtype
  have hg : LinearMap.range g = S.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let e : LinearMap.ker g ≃ₗ[k] ↥(S ⊓ LinearMap.ker f) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        rfl
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  have hd := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, e.finrank_eq] at hd
  exact hd

private theorem power_step (Y : End k T) (n : ℕ) (v : T) :
    (Y ^ (n + 1)) v = Y ((Y ^ n) v) := by
  rw [pow_succ'] <;> rfl

/-- The loss in the image of the second operator at level i is the
dimension in the kernel that survives i applications. -/
theorem level (X Y : End k T) (i : ℕ)
    (h : ∀ v, X v = 0 → (Y ^ (i + 1)) v = 0 →
      (Y ^ i) v ∈ LinearMap.range X ⊔ LinearMap.range (Y ^ (i + 1))) :
    finrank k ↥(LinearMap.ker X ⊓ LinearMap.ker (Y ^ (i+1))) +
      finrank k (LinearMap.range (Y ^ (i+1+1))) +
      finrank k ↥(LinearMap.range X ⊓ LinearMap.range (Y ^ (i+1))) ≤
    finrank k ↥(LinearMap.ker X ⊓ LinearMap.ker (Y ^ i)) +
      finrank k (LinearMap.range (Y ^ (i+1))) +
      finrank k ↥(LinearMap.range X ⊓ LinearMap.range (Y ^ i)) := by
  let K := LinearMap.ker X ⊓ LinearMap.ker (Y ^ (i + 1))
  let A := K.map (Y ^ i)
  let B := LinearMap.range (Y ^ (i + 1))
  let C := LinearMap.range X ⊓ LinearMap.range (Y ^ i)
  have hk : LinearMap.ker (Y ^ i) ≤ LinearMap.ker (Y ^ (i + 1)) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [power_step, hv, map_zero]
  have hr : B ≤ LinearMap.range (Y ^ i) := by
    change LinearMap.range (Y ^ (i + 1)) ≤ _
    rw [pow_succ]
    rintro _ ⟨v, rfl⟩
    exact ⟨Y v, rfl⟩
  have dA : finrank k A +
      finrank k ↥(LinearMap.ker X ⊓ LinearMap.ker (Y ^ i)) =
      finrank k K := by
    have he : K ⊓ LinearMap.ker (Y ^ i) =
        LinearMap.ker X ⊓ LinearMap.ker (Y ^ i) := by
      dsimp only [K]
      rw [inf_assoc, inf_eq_right.mpr hk]
    rw [← he]
    exact restricted_rank_nullity (Y ^ i) K
  have hA : A ≤ LinearMap.ker Y := by
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker, ← power_step]
    exact LinearMap.mem_ker.mp hv.2
  have hsup : A ⊔ B ≤ C ⊔ B := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (h v (LinearMap.mem_ker.mp hv.1) (LinearMap.mem_ker.mp hv.2))
    have ha' : a ∈ LinearMap.range (Y ^ i) := by
      have hsum : a + b ∈ LinearMap.range (Y ^ i) := by
        rw [hab]
        exact ⟨v, rfl⟩
      simpa using (LinearMap.range (Y ^ i)).sub_mem hsum (hr hb)
    exact Submodule.mem_sup.mpr ⟨a, ⟨ha, ha'⟩, b, hb, hab⟩
  have hcap : A ⊓ B ≤ B ⊓ LinearMap.ker Y :=
    le_inf inf_le_right (le_trans inf_le_left hA)
  have dB : finrank k (LinearMap.range (Y ^ (i + 1 + 1))) +
      finrank k ↥(B ⊓ LinearMap.ker Y) = finrank k B := by
    have he : B.map Y = LinearMap.range (Y ^ (i + 1 + 1)) := by
      ext z
      constructor
      · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, power_step Y (i + 1) v⟩
      · rintro ⟨v, rfl⟩
        exact ⟨(Y ^ (i + 1)) v, ⟨v, rfl⟩, (power_step Y (i + 1) v).symm⟩
    rw [← he]
    exact restricted_rank_nullity Y B
  have hCB : C ⊓ B = LinearMap.range X ⊓ B := by
    dsimp only [C]
    rw [inf_assoc, inf_eq_right.mpr hr]
  have dsup := Submodule.finrank_mono hsup
  have dcap := Submodule.finrank_mono hcap
  have dAB := Submodule.finrank_sup_add_finrank_inf_eq A B
  have dCB := Submodule.finrank_sup_add_finrank_inf_eq C B
  rw [hCB] at dCB
  change finrank k K +
      finrank k (LinearMap.range (Y ^ (i + 1 + 1))) +
      finrank k ↥(LinearMap.range X ⊓ B) ≤
    finrank k ↥(LinearMap.ker X ⊓ LinearMap.ker (Y ^ i)) +
      finrank k B + finrank k C
  omega

/-- When the rank bound fails there is a chain starting in the kernel
whose last vector survives modulo the two images. -/
theorem chain (X Y : End k T) (hn : IsNilpotent Y)
    (hr : 2 * finrank k (LinearMap.range X) < finrank k (LinearMap.ker Y)) :
    ∃ (i : ℕ) (v : T), X v = 0 ∧ (Y ^ (i + 1)) v = 0 ∧
      (Y ^ i) v ∉ LinearMap.range X ⊔ LinearMap.range (Y ^ (i + 1)) := by
  by_contra h
  have hall (i : ℕ) (v : T) (hx : X v = 0) (hy : (Y ^ (i + 1)) v = 0) :
      (Y ^ i) v ∈ LinearMap.range X ⊔ LinearMap.range (Y ^ (i + 1)) := by
    by_contra hv
    exact h ⟨i, v, hx, hy, hv⟩
  have bound (i : ℕ) :
      finrank k ↥(LinearMap.ker X ⊓ LinearMap.ker (Y ^ i)) +
        finrank k (LinearMap.range (Y ^ (i + 1))) +
        finrank k ↥(LinearMap.range X ⊓ LinearMap.range (Y ^ i)) ≤
      finrank k (LinearMap.range Y) + finrank k (LinearMap.range X) := by
    induction i with
    | zero =>
      have hi : (LinearMap.ker X).map (Y ^ 0) = LinearMap.ker X := by
        rw [pow_zero]
        ext v
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hv
          exact ⟨v, hv, rfl⟩
      have hd := restricted_rank_nullity (Y ^ 0) (LinearMap.ker X)
      rw [hi] at hd
      have hm := Submodule.finrank_mono
        (show LinearMap.range X ⊓ LinearMap.range (Y ^ 0) ≤
          LinearMap.range X from inf_le_left)
      rw [show Y ^ (0 + 1) = Y from pow_one Y]
      omega
    | succ i ih =>
      exact le_trans (level X Y i (hall i)) ih
  obtain ⟨n, hn'⟩ := hn
  have hend := bound n
  have hk : LinearMap.ker X ≤ LinearMap.ker (Y ^ n) := by
    intro v _
    rw [LinearMap.mem_ker, hn'] <;> rfl
  rw [inf_eq_left.mpr hk] at hend
  have hX := LinearMap.finrank_range_add_finrank_ker X
  have hY := LinearMap.finrank_range_add_finrank_ker Y
  omega

end RankCriteria.BlockCount

end
