-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.KoszulSigns
public import RankCriteria.CyclicData

@[expose] public section
noncomputable section

namespace RankCriteria.KoszulSupport

open Module

open KoszulRows CyclicData
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [LinearOrder ι]

private theorem expense_step (p a : ℕ) (hp : 2 ≤ p) (ha : 0 < a) :
    expense p (a - 1) + jump p a = expense p a := by
  simp only [expense, jump, Nat.even_iff]
  split
  · have hd : a / 2 = (a - 1) / 2 + 1 := by omega
    rw [hd, Nat.mul_add, Nat.mul_one]
    omega
  · have hd : a / 2 = (a - 1) / 2 := by omega
    rw [hd]
    omega

private theorem power_bound (w : A → ι → ℕ) (H : X → ι → ℕ)
    (L : ι → End k (A → X → k))
    (hL : ∀ i (q : ι → ℕ) (f : A → X → k),
      (∀ b x, f b x ≠ 0 → ∀ j, q j + w b j ≤ H x j) →
      ∀ b x, L i f b x ≠ 0 → ∀ j, q j + (if j = i then 1 else 0) + w b j ≤ H x j)
    (i : ι) (q : ι → ℕ) (f : A → X → k)
    (hf : ∀ b x, f b x ≠ 0 → ∀ j, q j + w b j ≤ H x j)
    (m : ℕ) :
    ∀ b x, ((L i) ^ m) f b x ≠ 0 →
      ∀ j, q j + (if j = i then m else 0) + w b j ≤ H x j := by
  induction m with
  | zero =>
    rw [pow_zero]
    intro b x h j
    simpa only [ite_self, Nat.add_zero] using hf b x h j
  | succ m ih =>
    intro b x h j
    rw [pow_succ'] at h
    change L i (((L i) ^ m) f) b x ≠ 0 at h
    have hj := hL i (fun t => q t + (if t = i then m else 0))
      (((L i) ^ m) f) ih b x h j
    by_cases hji : j = i
    · simpa only [if_pos hji, Nat.succ_eq_add_one, Nat.add_assoc] using hj
    · simpa only [if_neg hji, Nat.add_zero] using hj

theorem shift (p : ℕ) (w : A → ι → ℕ) (H : X → ι → ℕ) (hp : 2 ≤ p)
    (L : ι → End k (A → X → k))
    (hL : ∀ i (q : ι → ℕ) (f : A → X → k),
      (∀ b x, f b x ≠ 0 → ∀ j, q j + w b j ≤ H x j) →
      ∀ b x, L i f b x ≠ 0 → ∀ j, q j + (if j = i then 1 else 0) + w b j ≤ H x j)
    (n : ℕ) (F : Rows k ι A X) (hF : supported p w H n F) :
    supported p w H (n+1) (delta p L F) := by
  intro α b x h
  change (∑ i, term p L i F α) b x ≠ 0 at h
  have hex : ∃ i, term p L i F α b x ≠ 0 := by
    by_contra! hz
    apply h
    simp only [Finset.sum_apply, hz, Finset.sum_const_zero]
  obtain ⟨i, ht⟩ := hex
  have hi : 0 < α i := by
    by_contra hzero
    apply ht
    simp [term, hzero]
  have hv : ((L i) ^ jump p (α i)) (F (down α i)) b x ≠ 0 := by
    intro hz
    apply ht
    simp only [term, if_pos hi, Pi.smul_apply, hz, smul_zero]
  have hbase : ∃ c y, F (down α i) c y ≠ 0 := by
    by_contra! hz
    have hzero : F (down α i) = 0 := by
      funext c y
      exact hz c y
    apply hv
    simp [hzero]
  obtain ⟨c, y, hcy⟩ := hbase
  constructor
  · rw [← KoszulSigns.decrease α i hi, (hF (down α i) c y hcy).1]
  · have hq : ∀ c y, F (down α i) c y ≠ 0 →
        ∀ j, expense p (down α i j) + w c j ≤ H y j := by
      intro c' y' hn
      exact (hF (down α i) c' y' hn).2
    intro j
    have hj := power_bound w H L hL i (fun t => expense p (down α i t))
      (F (down α i)) hq (jump p (α i)) b x hv j
    by_cases hji : j = i
    · subst j
      simpa [down, expense_step p (α i) hp hi] using hj
    · simpa only [down, if_neg hji, Nat.add_zero] using hj

end RankCriteria.KoszulSupport

end
