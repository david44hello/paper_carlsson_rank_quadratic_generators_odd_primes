-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Slots

@[expose] public section
noncomputable section

namespace RankCriteria.Incidence

open Module

open Finset Slots
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- The single linear terms use each outside direction at most P times.
All nonlinear terms together contribute at most twice the excess. -/
theorem budget (P q e : ℕ) (degree : α → ℕ) (linear : α → β → ℕ)
    (hcol : ∀ a, (∑ i, linear i a) ≤ P)
    (hrow : ∀ i, (∑ a, linear i a) ≤ degree i)
    (ht : (∑ i, degree i) = Fintype.card β * P + e)
    (hn : Fintype.card β * P ≤ (∑ i, ∑ a, linear i a) + e)
    (D j c : ℕ) (hj : 1 ≤ j) (U : Finset β) (hU : U.card ≤ c)
    (hkill : ∀ i, P+j ≤ degree i → (∑ a ∈ Uᶜ, linear i a) ≤ D*q) :
    let w := fun i => degree i - P
    count w j * (P+1) ≤ c*P+2*e+count w j * (D*q) := by
  classical
  let s : Finset α := univ.filter fun i => j ≤ degree i - P
  let r : α → ℕ := fun i => degree i - (∑ a, linear i a)
  change s.card * (P+1) ≤ c*P+2*e+s.card * (D*q)
  have hsub (f : α → ℕ) : (∑ i ∈ s, f i) ≤ ∑ i, f i := by
    have heq := Finset.sum_add_sum_compl s f
    omega
  have hr : (∑ i, r i) ≤ 2*e := by
    have heq : (∑ i, ∑ a, linear i a) + (∑ i, r i) = ∑ i, degree i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.add_sub_of_le (hrow i))
    omega
  have hout : (∑ i ∈ s, ∑ a ∈ U, linear i a) ≤ c*P := by
    calc
      _ ≤ ∑ i, ∑ a ∈ U, linear i a :=
        hsub (fun i => ∑ a ∈ U, linear i a)
      _ = ∑ a ∈ U, ∑ i, linear i a := Finset.sum_comm
      _ ≤ ∑ _a ∈ U, P := Finset.sum_le_sum (fun a _ => hcol a)
      _ = U.card * P := by simp [nsmul_eq_mul]
      _ ≤ c*P := Nat.mul_le_mul_right P hU
  have hpoint (i : α) (hi : i ∈ s) :
      P+1 ≤ (∑ a ∈ U, linear i a) + r i + D*q := by
    have hji : j ≤ degree i - P := (Finset.mem_filter.mp hi).2
    have hdeg : P+j ≤ degree i := by omega
    have hk := hkill i hdeg
    have hsplit := Finset.sum_add_sum_compl U (linear i)
    have hri := hrow i
    dsimp [r]
    omega
  calc
    s.card * (P+1) = ∑ _i ∈ s, (P+1) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, ((∑ a ∈ U, linear i a) + r i + D*q) :=
      Finset.sum_le_sum hpoint
    _ = (∑ i ∈ s, ∑ a ∈ U, linear i a) + (∑ i ∈ s, r i) +
        s.card * (D*q) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [nsmul_eq_mul]
    _ ≤ c*P+2*e+s.card * (D*q) :=
      Nat.add_le_add (Nat.add_le_add hout ((hsub r).trans hr)) (le_refl _)

theorem excess (P e : ℕ) (degree : α → ℕ) (h : ℕ)
    (ht : (∑ i, degree i) = h * P + e) (hshort : Fintype.card α < h) :
    P + e ≤ ∑ i, (degree i - P) := by
  have hd : (∑ i, degree i) ≤
      Fintype.card α * P + (∑ i, (degree i - P)) := by
    calc
      _ ≤ ∑ i, (P + (degree i - P)) := by
        apply Finset.sum_le_sum
        intro i _
        omega
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [nsmul_eq_mul]
  have hc : (Fintype.card α + 1) * P ≤ h * P :=
    Nat.mul_le_mul_right P (Nat.succ_le_of_lt hshort)
  rw [Nat.add_mul, Nat.one_mul] at hc
  omega

end RankCriteria.Incidence

end
