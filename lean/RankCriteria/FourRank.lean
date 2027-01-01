-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.PlaneSplit
public import RankCriteria.PlaneRestrict
public import RankCriteria.MaxRank

@[expose] public section
noncomputable section

namespace RankCriteria.FourRank

open Module

open Planes
variable {k X Y V W : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k V] [FiniteDimensional k W]

private theorem smaller (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) (U : Submodule k X) :
    width (side (F.domRestrict U)) ≤ width (side F) := by
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,v,rfl⟩
  exact Submodule.subset_span ⟨x.val,v,rfl⟩

private theorem maximize (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) :
    ∃ t, ∀ v, value F v ≤ value F t := by
  classical
  obtain ⟨n,hn,hmax⟩ := (Set.finite_Iic (finrank k X)).subset
    (show Set.range (value F) ⊆ Set.Iic (finrank k X) by
      rintro _ ⟨v,rfl⟩
      exact LinearMap.finrank_range_le _) |>.exists_maximal (Set.range_nonempty _)
  obtain ⟨t,rfl⟩ := hn
  refine ⟨t,fun v => ?_⟩
  exact le_of_not_gt fun h => h.not_ge (hmax ⟨v,rfl⟩ h.le)

private theorem vanish (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W)
    (h : ∀ v, value F.flip v = 0) : width F = 0 := by
  have hf (x y v) : F x y v = 0 := by
    have hh : LinearMap.range ((side F.flip).flip v) = ⊥ :=
      Submodule.finrank_eq_zero.mp (h v)
    have hy : (side F.flip).flip v y ∈ LinearMap.range ((side F.flip).flip v) := ⟨y,rfl⟩
    rw [hh,Submodule.mem_bot] at hy
    exact LinearMap.congr_fun hy x
  have hp : plane F = ⊥ := by
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro _ ⟨x,y,rfl⟩
    change F x y = 0
    exact LinearMap.ext (hf x y)
  simp [width,hp]

private theorem pivot [Infinite k] (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) (t : V)
    (h : ∀ v, value F v ≤ value F t) :
    width (side (F.domRestrict (cut F t))) ≤ value F t := by
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,v,rfl⟩
  exact MaxRank.map_ker_le_range_of_max_finrank (side F).flip t h v
    (Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩)

private theorem crossCount (A B r j a b c d : ℕ)
    (hu : a ≤ A) (hv : b+j ≤ B) (hk : c ≤ j) (hw : d+r ≤ A) :
    a*b + c*d + r*j ≤ A*B := by
  calc
    _ ≤ A*b + j*d + r*j := by gcongr
    _ = A*b + j*(d+r) := by ring
    _ ≤ A*b + j*A := by gcongr
    _ = A*(b+j) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
private theorem induction_bound [Infinite k] (n : ℕ)
    (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W)
    (hle : width (side F.flip) + finrank k Y ≤ n) :
    width F ≤ width (side F) * width (side F.flip) := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | ind n ih =>
    obtain ⟨t,ht⟩ := maximize F.flip
    by_cases hj : value F.flip t = 0
    · rw [vanish F (fun v => Nat.eq_zero_of_le_zero ((ht v).trans hj.le))]
      exact Nat.zero_le _
    let U := cut F t
    let K := cut F.flip t
    let G := F.domRestrict U
    let H := F.flip.domRestrict K
    have hr : value F t + finrank k U = finrank k X :=
      ((side F).flip t).finrank_range_add_finrank_ker
    have hdim : value F.flip t + finrank k K = finrank k Y :=
      ((side F.flip).flip t).finrank_range_add_finrank_ker
    have hU : width (side G.flip) + value F.flip t ≤ width (side F.flip) :=
      PlaneRestrict.decrease F t
    have hK : width (side H.flip) + value F t ≤ width (side F) :=
      PlaneRestrict.decrease F.flip t
    have hH : width (side H) ≤ value F.flip t := pivot F.flip t ht
    have ig : width G ≤ width (side G) * width (side G.flip) :=
      ih _ (show width (side G.flip) + finrank k Y < n by omega) G le_rfl
    have ih' : width H.flip ≤ width (side H.flip) * width (side H) :=
      ih _ (show width (side H) + finrank k K < n by omega) H.flip le_rfl
    have hv : width H.flip = width H := by unfold width; rw [plane_flip]
    rw [hv,Nat.mul_comm] at ih'
    have hs := PlaneSplit.sum F U K
    rw [show finrank k X - finrank k U = value F t by omega,
        show finrank k Y - finrank k K = value F.flip t by omega] at hs
    exact hs.trans ((Nat.add_le_add (Nat.add_le_add ig ih') (Nat.le_refl _)).trans
      (crossCount _ _ _ _ _ _ _ _ (smaller F U) hU hH hK))

/-- With blocks F(x,y) : V → W, their span has dimension at most
the product of the two ranks obtained by evaluating on V and
grouping that input with one of the two outer inputs. -/
theorem inequality [Infinite k] (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) :
    width F ≤ width (side F) * width (side F.flip) := by
  exact induction_bound _ F le_rfl

end RankCriteria.FourRank

end
