-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LogAction

@[expose] public section
noncomputable section

namespace RankCriteria.LogSwap

open Module

open RankCriteria.LogAction
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

private theorem insert_add (x H K : End k T) (n : ℕ) :
    LogAction.insert x (H + K) n =
      LogAction.insert x H n + LogAction.insert x K n := by
  induction n with
  | zero => simp [LogAction.insert]
  | succ n ih =>
    simp only [LogAction.insert, ih, add_mul, mul_add]
    abel

private theorem insert_smul (x : End k T) (c : k) (H : End k T) (n : ℕ) :
    LogAction.insert x (c • H) n = c • LogAction.insert x H n := by
  induction n with
  | zero => simp [LogAction.insert]
  | succ n ih =>
    simp only [LogAction.insert, ih, smul_mul_assoc, mul_smul_comm, smul_add]

private def transportLinear (p : ℕ) (g : (End k T)ˣ) :
    End k T →ₗ[k] End k T where
  toFun := transport p g
  map_add' H K := by
    simp only [transport, add_mul, insert_add, smul_add, Finset.sum_add_distrib]
  map_smul' c H := by
    change transport p g (c • H) = c • transport p g H
    simp only [transport, smul_mul_assoc, insert_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    exact smul_comm _ _ _

private theorem map_transport (p : ℕ) (u : (End k T)ˣ)
    (F : End k T →ₗ[k] End k T)
    (hl : ∀ A : End k T, F (u.val * A) = u.val * F A)
    (hr : ∀ A : End k T, F (A * u.val) = F A * u.val)
    (H : End k T) :
    F (transport p u H) = transport p u (F H) := by
  have hl' (A : End k T) :
      F ((u.val - 1) * A) = (u.val - 1) * F A := by
    simp only [sub_mul, one_mul, map_sub, hl]
  have hr' (A : End k T) :
      F (A * (u.val - 1)) = F A * (u.val - 1) := by
    simp only [mul_sub, mul_one, map_sub, hr]
  have hp (A : End k T) (n : ℕ) :
      F (A * (u.val - 1) ^ n) = F A * (u.val - 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, hr', ih, mul_assoc]
  have hi (A : End k T) (n : ℕ) :
      F (LogAction.insert (u.val - 1) A n) =
        LogAction.insert (u.val - 1) (F A) n := by
    induction n with
    | zero => simp [LogAction.insert]
    | succ n ih =>
      simp only [LogAction.insert, map_add, hp, hl', ih]
  unfold transport
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [map_smul, hi, hr]

private theorem transport_left (p : ℕ) (g : (End k T)ˣ)
    (z : End k T) (hz : Commute g.val z) (H : End k T) :
    transport p g (z * H) = z * transport p g H := by
  let F : End k T →ₗ[k] End k T :=
    { toFun := fun A => z * A
      map_add' := fun A B => mul_add z A B
      map_smul' := by
        intro c A
        change z * (c • A) = c • (z * A)
        rw [mul_smul_comm] }
  symm
  refine map_transport p g F ?_ ?_ H
  · intro A
    change z * (g.val * A) = g.val * (z * A)
    rw [← mul_assoc, ← hz.eq, mul_assoc]
  · intro A
    change z * (A * g.val) = z * A * g.val
    exact (mul_assoc _ _ _).symm

private theorem transport_right (p : ℕ) (g : (End k T)ˣ)
    (z : End k T) (hz : Commute g.val z) (H : End k T) :
    transport p g (H * z) = transport p g H * z := by
  let F : End k T →ₗ[k] End k T :=
    { toFun := fun A => A * z
      map_add' := fun A B => add_mul A B z
      map_smul' := by
        intro c A
        change (c • A) * z = c • (A * z)
        rw [smul_mul_assoc] }
  symm
  refine map_transport p g F ?_ ?_ H
  · intro A
    change g.val * A * z = g.val * (A * z)
    exact mul_assoc _ _ _
  · intro A
    change A * g.val * z = A * z * g.val
    rw [mul_assoc, hz.eq, ← mul_assoc]

theorem swap (p : ℕ) (g u : (End k T)ˣ) (hgu : Commute g.val u.val) (H : End k T) :
    transport p g (transport p u H) = transport p u (transport p g H) := by
  refine map_transport p u (transportLinear p g) ?_ ?_ H
  · exact transport_left p g u.val hgu
  · exact transport_right p g u.val hgu

theorem difference (p : ℕ) (g u : (End k T)ˣ) (hgu : Commute g.val u.val) (H : End k T) :
    diff g (transport p u H) = transport p u (diff g H) := by
  have hi : Commute u.val g.inv := by
    show u.val * g.inv = g.inv * u.val
    calc
      u.val * g.inv = (g.inv * g.val) * (u.val * g.inv) := by
        rw [g.inv_val, one_mul]
      _ = g.inv * ((g.val * u.val) * g.inv) := by
        simp only [mul_assoc]
      _ = g.inv * u.val := by
        rw [hgu.eq, mul_assoc u.val g.val g.inv, g.val_inv, mul_one]
  have hsub (A B : End k T) :
      transport p u (A - B) = transport p u A - transport p u B :=
    map_sub (transportLinear p u) A B
  unfold diff
  rw [hsub, transport_right p u g.inv hi, transport_left p u g.val hgu.symm]

end RankCriteria.LogSwap

end
