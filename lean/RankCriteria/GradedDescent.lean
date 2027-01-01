-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.KoszulCommute

@[expose] public section
noncomputable section

namespace RankCriteria.GradedDescent

open Module

open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]

def homogeneous (j : ℕ) (Y : (ι → ℕ) → V) : Prop :=
  ∀ α, (∑ i, α i) ≠ j → Y α = 0

def exactRows (p : ℕ) (L : ι → End k V) : Prop :=
  ∀ j Y, homogeneous (j+1) Y → delta p L Y = 0 →
    ∃ B, homogeneous j B ∧ delta p L B = Y

private lemma delta_single (p : ℕ) (L : ι → End k V)
    (F : (ι → ℕ) → V) (i : ι) :
    delta p L F (Pi.single i 1) = L i (F 0) := by
  let e : ι → ℕ := Pi.single i 1
  have hei : e i = 1 := by
    simp [e]
  have he : ∀ j, j ≠ i → e j = 0 := by
    intro j hj
    simp [e, Pi.single_apply, hj]
  have hd : down e i = 0 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [down, hei]
    · simp [down, hj, he j hj]
  have hs : KoszulRows.sign k e i = 1 := by
    have hz : (∑ j ∈ Finset.univ.filter (fun j => j < i), e j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact he j (ne_of_lt (Finset.mem_filter.mp hj).2)
    unfold KoszulRows.sign
    rw [hz, pow_zero]
  have hjump : jump p 1 = 1 := by
    have hodd : ¬ Even (1 : ℕ) := by
      rintro ⟨m, hm⟩
      omega
    exact if_neg hodd
  change (∑ j, KoszulRows.term p L j F e) = L i (F 0)
  rw [Finset.sum_eq_single i]
  · simp [KoszulRows.term, hei, hs, hd, hjump]
  · intro j _ hj
    simp [KoszulRows.term, he j hj]
  · simp

/-- Finite downward elimination followed by extraction of the edge row. -/
theorem descend (p : ℕ) (L : ι → End k V) (hex : exactRows p L)
    (D : End k V) (hD : ∀ v, D (D v) = 0) (hc : ∀ i, Commute (L i) D)
    (Y : ℕ → (ι → ℕ) → V) (N : ℕ) (hb : ∀ j, N < j → Y j = 0)
    (hY : ∀ j, homogeneous j (Y j)) (hz : D (Y 0 0) = 0)
    (hy : ∀ j α, delta p L (Y j) α = (-1:k)^j • D (Y (j+1) α)) :
    ∃ v B : V, D v = 0 ∧ (∀ i, L i v = 0) ∧ Y 0 0 = v + D B := by
  have hpush (j : ℕ) (A C : (ι → ℕ) → V)
      (ha : delta p L A = Y j - (-1 : k)^j • (fun β => D (C β)))
      (α : ι → ℕ) :
      delta p L (fun β => D (A β)) α = D (Y j α) := by
    rw [← KoszulCommute.naturality p L D hc A α, ha,
      Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, hD,
      smul_zero, sub_zero]
  have step : ∀ m n : ℕ, N ≤ n + m →
      ∃ B A : (ι → ℕ) → V, homogeneous n B ∧ homogeneous (n+1) A ∧
        delta p L B = Y (n+1) - (-1 : k)^(n+1) • (fun α => D (A α)) := by
    intro m
    induction m with
    | zero =>
      intro n hn
      refine ⟨0, 0, ?_, ?_, ?_⟩
      · intro α _
        rfl
      · intro α _
        rfl
      · rw [hb (n+1) (by omega), map_zero]
        funext α
        simp
    | succ m ih =>
      intro n hn
      obtain ⟨A, C, hA, _, ha⟩ := ih (n+1) (by omega)
      have hrow : homogeneous (n+1)
          (Y (n+1) - (-1 : k)^(n+1) • (fun α => D (A α))) := by
        intro α hα
        simp [hY (n+1) α hα, hA α hα]
      have hclosed : delta p L
          (Y (n+1) - (-1 : k)^(n+1) • (fun α => D (A α))) = 0 := by
        rw [map_sub, map_smul]
        funext α
        rw [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, hy,
          hpush (n+1+1) A C ha α, sub_self]
      obtain ⟨B, hB, heq⟩ := hex n _ hrow hclosed
      exact ⟨B, A, hB, hA, heq⟩
  obtain ⟨B, A, _, _, hB⟩ := step N 0 (by omega)
  have hedge : delta p L (Y 0) = delta p L (fun α => D (B α)) := by
    funext α
    rw [hy, pow_zero, one_smul, hpush (0+1) B A hB α]
  refine ⟨Y 0 0 - D (B 0), B 0, ?_, ?_, (sub_add_cancel _ _).symm⟩
  · rw [map_sub, hz, hD, sub_zero]
  · intro i
    rw [map_sub, ← delta_single p L (Y 0) i, hedge,
      delta_single p L (fun α => D (B α)) i, sub_self]

end RankCriteria.GradedDescent

end
