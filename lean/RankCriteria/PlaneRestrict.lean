-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Planes

@[expose] public section
noncomputable section

namespace RankCriteria.PlaneRestrict

open Module

open Planes
variable {k X Y V W : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k V] [FiniteDimensional k W]

private theorem rank_bound
    {A B C : Type*}
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    (T : A →ₗ[k] B) (L : LinearMap.ker T →ₗ[k] C)
    {P : Submodule k B} {Q : Submodule k C}
    (him : P ≤ LinearMap.range T)
    (hker : Q ≤ LinearMap.range L) :
    finrank k P + finrank k Q ≤ finrank k A := by
  have hL : finrank k (LinearMap.range L) ≤ finrank k (LinearMap.ker T) := by
    calc
      _ ≤ finrank k (LinearMap.range L) + finrank k (LinearMap.ker L) :=
        Nat.le_add_right _ _
      _ = finrank k (LinearMap.ker T) := L.finrank_range_add_finrank_ker
  calc
    _ ≤ finrank k (LinearMap.range T) + finrank k (LinearMap.ker T) :=
      Nat.add_le_add (Submodule.finrank_mono him)
        ((Submodule.finrank_mono hker).trans hL)
    _ = finrank k A := T.finrank_range_add_finrank_ker

set_option maxHeartbeats 1000000 in
theorem decrease (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) (t : V) :
    width (side (F.domRestrict (cut F t)).flip) + value F.flip t ≤ width (side F.flip) := by
  let S : Submodule k (X →ₗ[k] W) := plane (side F.flip)
  let R : (X →ₗ[k] W) →ₗ[k] (cut F t →ₗ[k] W) :=
    { toFun := fun f => f.domRestrict (cut F t)
      map_add' := by
        intro f g
        apply LinearMap.ext
        intro x
        rfl
      map_smul' := by
        intro a f
        apply LinearMap.ext
        intro x
        rfl }
  let T : S →ₗ[k] (cut F t →ₗ[k] W) := R.domRestrict S
  let L : LinearMap.ker T →ₗ[k] (X →ₗ[k] W) :=
    S.subtype.comp (LinearMap.ker T).subtype
  have hmem (y : Y) (v : V) : side F.flip y v ∈ S := by
    apply Submodule.subset_span
    exact ⟨y, v, rfl⟩
  have him : plane (side (F.domRestrict (cut F t)).flip) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, v, rfl⟩
    refine ⟨⟨side F.flip y v, hmem y v⟩, ?_⟩
    apply LinearMap.ext
    intro x
    rfl
  have hker : LinearMap.range ((side F.flip).flip t) ≤ LinearMap.range L := by
    rintro _ ⟨y, rfl⟩
    let f : S := ⟨side F.flip y t, hmem y t⟩
    have hf : f ∈ LinearMap.ker T := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      have hx : (side F).flip t x.val = 0 :=
        LinearMap.mem_ker.mp x.property
      exact congrArg (fun g : Y →ₗ[k] W => g y) hx
    exact ⟨⟨f, hf⟩, rfl⟩
  unfold width value
  exact rank_bound T L him hker

end RankCriteria.PlaneRestrict

end
