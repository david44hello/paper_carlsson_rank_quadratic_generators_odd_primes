-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpControl
public import RankCriteria.SharpKernel
public import RankCriteria.MaxRank

@[expose] public section
noncomputable section

namespace RankCriteria.SharpCount

open Module

open SharpOperators
variable {k V Y : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

theorem count [Infinite k] (R F : Submodule k V) (hr : R ≤ F)
    (N : Y →ₗ[k] End k V) (hm : ∀ y, ∀ r ∈ R, N y r ∈ F)
    (hc : ∀ y z, ∀ r ∈ R, N y (N z r) = N z (N y r))
    (hp : ∀ y, ∀ r ∈ R, ∃ f ∈ F, f - N y f = r) :
    4*finrank k (LinearMap.range (restrict R N)) ≤ (finrank k F)^2 := by
  classical
  let M := restrict R N
  let rank := fun r : R => finrank k (LinearMap.range (M.flip r))
  have hex : ∀ t : ℕ, (∀ r, rank r ≤ t) → ∃ r, ∀ w, rank w ≤ rank r := by
    intro t
    induction t with
    | zero => exact fun h => ⟨0,fun w => (h w).trans (Nat.zero_le _)⟩
    | succ t ih =>
      intro h
      by_cases ex : ∃ r, rank r = t+1
      · obtain ⟨r,hr⟩ := ex
        exact ⟨r,fun z => (h z).trans hr.ge⟩
      · exact ih fun r => by have := h r; have hn : rank r ≠ t+1 := fun e => ex ⟨r,e⟩; omega
  obtain ⟨r,hmax⟩ := hex (finrank k V) (fun r => Submodule.finrank_le _)
  by_cases hzero : r = 0
  · have he : M = 0 := by
      ext y x
      have h := hmax x
      unfold rank at h
      rw [hzero,map_zero,LinearMap.range_zero,finrank_bot] at h
      replace h := Nat.eq_zero_of_le_zero h
      have bot := Submodule.finrank_eq_zero.mp h
      change M.flip x y = 0
      rw [LinearMap.range_eq_bot.mp bot]; rfl
    change 4*finrank k (LinearMap.range M) ≤ _
    rw [he,LinearMap.range_zero,finrank_bot,mul_zero]
    exact Nat.zero_le _
  let W := LinearMap.range (M.flip r)
  have hw : W ≤ F := by
    rintro _ ⟨y,rfl⟩
    exact hm y _ r.property
  let H := LinearMap.range M
  let ev : H →ₗ[k] V :=
    { toFun f := f.val r
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hev : LinearMap.range ev = W := by
    ext z
    constructor
    · rintro ⟨⟨_,⟨y,rfl⟩⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨M y,⟨y,rfl⟩⟩,rfl⟩
  let K := (LinearMap.ker ev).map H.subtype
  have hdim : finrank k K + finrank k W = finrank k H := by
    have h := ev.finrank_range_add_finrank_ker
    rw [hev, add_comm] at h
    rwa [show finrank k K = finrank k (LinearMap.ker ev) from
      ((LinearMap.ker ev).equivMapOfInjective H.subtype H.subtype_injective).symm.finrank_eq]
  have rep (f) (hf : f ∈ K) : ∃ y, M y = f ∧ M y r = 0 := by
    obtain ⟨g,hg,rfl⟩ := hf
    obtain ⟨y,hy⟩ := g.property
    exact ⟨y,hy,by rw [hy]; exact hg⟩
  have hker : finrank k K + finrank k W ≤ finrank k W * (finrank k F - finrank k W) := by
    refine SharpKernel.bound R F W hr hw r hzero K ?_ ?_ ?_
      (SharpControl.fixed R F N hm hc hp r)
    · intro f hf
      obtain ⟨y,rfl,hy⟩ := rep f hf
      exact hy
    · intro f hf u
      obtain ⟨y,rfl,hy⟩ := rep f hf
      exact MaxRank.map_ker_le_range_of_max_finrank M.flip r hmax u ⟨y,hy,rfl⟩
    · intro f hf u hu
      obtain ⟨y,rfl,hy⟩ := rep f hf
      obtain ⟨z,hz⟩ := hu
      change N z r = u.val at hz
      change N y r = 0 at hy
      change N y u.val = 0
      rw [← hz,hc _ _ _ r.property,hy,map_zero]
  rw [hdim] at hker
  have he : finrank k W + (finrank k F - finrank k W) = finrank k F :=
    Nat.add_sub_of_le (Submodule.finrank_mono hw)
  change 4 * finrank k H ≤ _
  apply le_trans (Nat.mul_le_mul_left 4 hker)
  conv_rhs => rw [← he]
  nlinarith [sq_nonneg ((finrank k W : ℤ) - (finrank k F - finrank k W : ℕ))]

end RankCriteria.SharpCount

end
