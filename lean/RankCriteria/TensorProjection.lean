-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.OrbitLift
public import RankCriteria.TensorAction
public import RankCriteria.TensorMu
public import RankCriteria.TensorBound
public import RankCriteria.TopRow
public import RankCriteria.TensorTerminal
public import RankCriteria.SlotOrbits

@[expose] public section
noncomputable section

namespace RankCriteria.TensorProjection

open Module

open TensorEntry SlotMaps Rotation CyclicData CyclicStage KoszulRows KoszulSpike EndpointBasis
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A] [DecidableEq A]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private theorem pulse_eq (p : ℕ) [Fact p.Prime] (b c : A) :
    pulse (ZMod p) c (pureRow p b) =
      TensorTerminal.column b (atom (ZMod p) c) := by
  classical
  funext i x
  by_cases h : i = c <;> by_cases h' : x = pureRow p b <;>
    simp [pulse,TensorTerminal.column,atom,h,h']

/-- A cyclic cochain projection on tensor powers of a monomial space.
The horizontal resolution uses each coordinate translation minus one. -/
theorem projection (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ)
    (hphase : ∀ j : ℕ, 0 < j → j < p-1 → a.val^j ≠ 1)
    (w : A → ι → ℕ) (hw : ∀ b, (∑ i, w b i) ≤ p-1)
    (o : A) (ho : ∀ b, w b = 0 → b = o)
    (top : ι → A)
    (htop : ∀ b, (∑ i, w b i) = p-1 → ∀ i j, w (top i) j = if j = i then p-1 else 0)
    (t u : ι → Matrix A A (ZMod p))
    (hinv : ∀ i, t i * u i = 1)
    (ht : ∀ i j, Commute (t i) (t j)) (hu : ∀ i j, Commute (u i) (u j))
    (htp : ∀ i, t i ^ p = 1) (hup : ∀ i, u i ^ p = 1)
    (hl : ∀ i, triangular w i (t i)) (hr : ∀ i, triangular w i (u i))
    (hkill : ∀ b, (∑ i, w b i) = p-1 → ∀ i j, j ≠ i →
      (t j - 1).mulVec (atom (ZMod p) (top i)) = 0)
    (hnorm : ∀ b, (∑ i, w b i) = p-1 → ∀ i,
      ((t i - 1)^(p-1)).mulVec (atom (ZMod p) (top i)) = -atom (ZMod p) o) :
    let L := fun i => operate (ZMod p) (t i) (u i) - 1
    ∃ F : ℕ → Rows (ZMod p) ι A (ZMod p → A),
      F 0 = spike 0 (fun b => atom (ZMod p) (pureRow p b)) ∧
      (∀ n, supported p w (total w) n (F n) ∧
        act (symmetry (ZMod p) a.val.val (scale A a) n) (F n) = F n) ∧
      ∀ n, act (differential (ZMod p) p a.val.val (rotation p A) n) (F (n+1)) =
        fun α => ∑ i, term p L i (F n) α := by
  classical
  intro L
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ha : (a.val.val : ZMod p) ≠ 0 := by simpa using a.ne_zero
  have hpa : (a.val.val : ZMod p)^(p-1) = 1 := by
    simpa using ZMod.pow_card_sub_one_eq_one a.ne_zero
  have hp' : ((p-1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨hrot,hsc,hcov,hfree⟩ := SlotOrbits.cycles p A a
  obtain ⟨hc,hn⟩ := TensorAction.laws t u ht hu htp hup
  refine OrbitLift.construct p a.val.val hp (rotation p A) (scale A a) hrot hsc ha hpa hcov
    (by simpa using hphase) (pureRow p) (fun b c h => congrFun h 0) (fun _ => rfl)
    (fun _ => rfl) hfree w (total w) ?_ ?_ ?_ o top htop L ?_ ?_ hw ho hp' hc hn
    (fun i => TensorBound.increase w i _ _ (hl i) (hr i))
    (fun n i => (TensorCommute.commute (t i) (u i) a n).1)
    (fun n i => (TensorCommute.commute (t i) (u i) a n).2)
    (fun i => TensorMu.orbit (t i) (u i))
    (fun i => TensorMu.pure _ _ (hinv i))
  · intro b i
    simp [total,pureRow,ZMod.card]
  · intro x
    exact TensorSymmetry.weight w (Equiv.subRight (1 : ZMod p)) x
  · intro x
    exact TensorSymmetry.weight w (Equiv.mulLeft₀ a.val a.ne_zero) x
  · intro b hb i j hj
    have h := TensorTerminal.shift (t j) (u j) b (TopRow.fixed w hw j (u j) (hr j) b hb)
      (atom (ZMod p) (top i)) 1
    rw [pow_one,pow_one,hkill b hb i j hj] at h
    rw [pulse_eq]
    unfold L
    rw [h]
    funext c x
    simp [TensorTerminal.column]
  · intro b hb i
    rw [pulse_eq,pulse_eq]
    unfold L
    rw [TensorTerminal.shift _ _ _ (TopRow.fixed w hw i (u i) (hr i) b hb),hnorm b hb i]
    funext c x
    by_cases h : x = pureRow p b <;> simp [TensorTerminal.column,h]

end RankCriteria.TensorProjection

end
