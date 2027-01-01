-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.StringMaximum

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [Nontrivial T]
variable {L : Type*} [Nonempty L]

theorem attain (X : L → End k T) (p : ℕ)
    (hn : ∀ u, X u ^ (p-1) = 0) :
    ∃ m : ℕ, ¬ p ∣ m+1 ∧ (∀ u, X u ^ (m+1) = 0) ∧ ∃ u, X u ^ m ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∀ u, X u ^ n = 0 := ⟨p - 1, hn⟩
  have hall : ∀ u, X u ^ Nat.find hex = 0 := Nat.find_spec hex
  have hle : Nat.find hex ≤ p - 1 := Nat.find_min' hex hn
  have hpos : 0 < Nat.find hex := by
    apply Nat.pos_of_ne_zero
    intro hzero
    obtain ⟨u⟩ := ‹Nonempty L›
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    have hu := hall u
    rw [hzero, pow_zero] at hu
    apply ht
    simpa using congrArg (fun f : End k T => f t) hu
  let m := Nat.find hex - 1
  have hm : m + 1 = Nat.find hex := by
    dsimp [m]
    omega
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [hm]
    intro hdvd
    have hp := Nat.le_of_dvd hpos hdvd
    omega
  · rw [hm]
    exact hall
  · have hlt : m < Nat.find hex := by omega
    have hmin : ¬ (∀ u, X u ^ m = 0) := Nat.find_min hex hlt
    exact not_forall.mp hmin

end RankCriteria.StringMaximum

end
