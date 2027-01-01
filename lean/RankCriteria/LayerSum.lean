-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.LayerSum

open Module

open Finset

def width (d : ℕ → ℕ) (i w : ℕ) := d i - d (i+w)

private theorem ceil_bound (e a b : ℕ) (hab : e ≤ a * b) :
    ⌈2 * Real.sqrt e⌉₊ ≤ a + b := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  have hm : (e : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast hab
  have hs : (Real.sqrt (e : ℝ)) ^ 2 = (e : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hn : 0 ≤ (a : ℝ) + (b : ℝ) := by positivity
  by_contra! h
  have hp : 0 < 2 * Real.sqrt (e : ℝ) + ((a : ℝ) + (b : ℝ)) := by
    linarith
  have hprod := mul_pos (sub_pos.mpr h) hp
  nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private theorem drop_bound (r : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i ≤ r, d (i+1) < d i)
    (i n : ℕ) (hn : i + n ≤ r + 1) :
    d (i+n) + n ≤ d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (by omega)
    have hstep := hd (i+n) (by omega)
    change d (i+n+1) + (n+1) ≤ d i
    omega

theorem estimate (r l q ρ : ℕ) (hl : l ≤ r)
    (hdiv : r+1 = q*(r+1-l) + ρ) (hρ : ρ < r+1-l)
    (d : ℕ → ℕ) (hd : ∀ i ≤ r, d (i+1) < d i) (hr : d (r+1) = 0)
    (e : ℕ) (he : ∀ i ≤ l, e ≤ width d i (r+1-l) * width d (l-i) (r+1-l)) :
    q * ⌈2 * Real.sqrt e⌉₊ + 2 * ρ ≤ 2 * d 0 := by
  let w := r+1-l
  let c := ⌈2 * Real.sqrt e⌉₊
  change r+1 = q*w + ρ at hdiv
  have hw : l + w = r+1 := by
    dsimp [w]
    omega
  have hsum : ∀ j : ℕ, j ≤ q →
      j*c + d (j*w) ≤ d 0 + d (r+1-j*w) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hprev := ih (by omega)
      have hfit := Nat.mul_le_mul_right w hj
      rw [Nat.succ_mul] at hfit
      have hi : j*w ≤ l := by omega
      have hc : c ≤ width d (j*w) w + width d (l-j*w) w :=
        ceil_bound e _ _ (he (j*w) hi)
      have hf := drop_bound r d hd (j*w) w (by omega)
      have hb := drop_bound r d hd (l-j*w) w (by omega)
      unfold width at hc
      have hleft : l-j*w = r+1-(j*w+w) := by omega
      have hright : l-j*w+w = r+1-j*w := by omega
      rw [← hright] at hprev
      rw [Nat.succ_mul j c, Nat.succ_mul j w, ← hleft]
      omega
  have hq := hsum q le_rfl
  have hrem : r+1-q*w = ρ := by omega
  rw [hrem] at hq
  have htail := drop_bound r d hd (q*w) ρ (by omega)
  rw [← hdiv, hr] at htail
  have hstart := drop_bound r d hd 0 ρ (by omega)
  rw [Nat.zero_add] at hstart
  change q*c + 2*ρ ≤ 2 * d 0
  omega

end RankCriteria.LayerSum

end
