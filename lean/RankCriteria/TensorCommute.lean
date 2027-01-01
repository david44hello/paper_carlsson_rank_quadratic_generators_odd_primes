-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TensorSymmetry
public import RankCriteria.CyclicProjection
public import RankCriteria.Rotation
public import RankCriteria.SlotMaps

@[expose] public section
noncomputable section

namespace RankCriteria.TensorCommute

open Module

open TensorEntry SlotMaps Rotation CyclicProjection
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A] [DecidableEq A]

private def byRow (A : Type*) {X k : Type*} [Field k] :
    End k (X → k) →ₐ[k] End k (A → X → k) where
  toFun := each A
  map_one' := by ext f b x; rfl
  map_zero' := by ext f b x; rfl
  map_add' := by intros; ext f b x; rfl
  map_mul' := by intros; ext f b x; rfl
  commutes' := by intro r; ext f b x; rfl

theorem generator (t u : Matrix A A (ZMod p)) (σ : Equiv.Perm (ZMod p → A))
    (π : Equiv.Perm (ZMod p)) (hσ : ∀ x, σ x = x ∘ π) :
    Commute (operate (ZMod p) t u - 1) (each A (pull (ZMod p) σ)) := by
  refine Commute.sub_left ?_ (Commute.one_left _)
  change operate (ZMod p) t u * each A (pull (ZMod p) σ) =
    each A (pull (ZMod p) σ) * operate (ZMod p) t u
  apply LinearMap.ext
  intro f
  funext b x
  change operate (ZMod p) t u (fun c y => f c (σ y)) b x = operate (ZMod p) t u f b (σ x)
  simp only [hσ]
  exact TensorSymmetry.permute t u π f b x

theorem commute (t u : Matrix A A (ZMod p)) (a : (ZMod p)ˣ) (n : ℕ) :
    Commute (operate (ZMod p) t u - 1)
        (each A (differential (ZMod p) p a.val.val (rotation p A) n)) ∧
    Commute (operate (ZMod p) t u - 1)
        (each A (symmetry (ZMod p) a.val.val (scale A a) n)) := by
  let ρ := byRow (X := ZMod p → A) (k := ZMod p) A
  let L := operate (ZMod p) t u - 1
  have hr : Commute L (ρ (pull (ZMod p) (rotation p A))) :=
    generator t u _ (Equiv.subRight (1:ZMod p)) (fun _ => rfl)
  have hs : Commute L (ρ (pull (ZMod p) (scale A a))) :=
    generator t u _ (Equiv.mulLeft₀ a.val a.ne_zero) (fun _ => rfl)
  constructor
  · change Commute L (ρ (differential _ p a.val.val (rotation p A) n))
    unfold differential
    split
    · rw [average,map_smul,map_sum]
      refine Commute.smul_right ?_ _
      apply Commute.sum_right
      intro j _
      rw [map_smul,map_sub,map_one,map_pow]
      exact ((hr.pow_right _).sub_right (Commute.one_right _)).smul_right _
    · rw [map_pow,map_sub,map_one]
      exact (hr.sub_right (Commute.one_right _)).pow_right _
  · change Commute L (ρ (symmetry _ a.val.val (scale A a) n))
    rw [symmetry,map_smul]
    exact hs.smul_right _

end RankCriteria.TensorCommute

end
