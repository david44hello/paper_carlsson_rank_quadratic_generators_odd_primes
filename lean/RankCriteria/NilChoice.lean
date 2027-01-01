-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MaxRank

@[expose] public section
noncomputable section

namespace RankCriteria.NilChoice

open Module

variable {k A T : Type*} [Field k] [Infinite k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private theorem exists_max_finrank (F : T →ₗ[k] A →ₗ[k] T) :
    ∃ v : T, ∀ w : T,
      finrank k (LinearMap.range (F w)) ≤ finrank k (LinearMap.range (F v)) := by
  let r : T → ℕ := fun w => finrank k (LinearMap.range (F w))
  have aux : ∀ n : ℕ, (∀ w, r w ≤ n) → ∃ v, ∀ w, r w ≤ r v := by
    intro n
    induction n with
    | zero =>
        intro h
        exact ⟨0, fun w => (h w).trans (Nat.zero_le _)⟩
    | succ n ih =>
        intro h
        by_cases htop : ∃ v, r v = n.succ
        · obtain ⟨v, hv⟩ := htop
          refine ⟨v, fun w => ?_⟩
          rw [hv]
          exact h w
        · apply ih
          intro w
          exact Nat.le_of_lt_succ
            (lt_of_le_of_ne (h w) (fun hw => htop ⟨w, hw⟩))
  exact aux (finrank k T) (fun w => (LinearMap.range (F w)).finrank_le)

private def rankDrop (F : T →ₗ[k] A →ₗ[k] T) (v w : T) : Set k :=
  {t : k | ¬ finrank k (LinearMap.range (F v)) ≤
    finrank k (LinearMap.range (F (v + t • w)))}

private theorem finite_rankDrop (F : T →ₗ[k] A →ₗ[k] T) (v w : T) :
    (rankDrop F v w).Finite := by
  classical
  let p := LinearMap.range (F v)
  let b := finBasis k p
  have hpre (i : Fin (finrank k p)) :
      ∃ a : A, F v a = (b i : T) :=
    LinearMap.mem_range.mp (b i).property
  choose d hd using hpre
  have hli : LinearIndependent k (fun i => F v (d i)) := by
    simp_rw [hd]
    exact b.linearIndependent.map' p.subtype
      (LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext h))
  refine (MaxRank.finite_dependent_pencil
    (fun i => F v (d i)) (fun i => F w (d i)) hli).subset ?_
  intro t ht
  change ¬ LinearIndependent k (fun i => F v (d i) + t • F w (d i))
  intro hlin
  change ¬ finrank k p ≤ finrank k (LinearMap.range (F (v + t • w))) at ht
  apply ht
  let q := LinearMap.range (F (v + t • w))
  let u : Fin (finrank k p) → q :=
    fun i => ⟨F (v + t • w) (d i), ⟨d i, rfl⟩⟩
  have hu : LinearIndependent k u := by
    apply LinearIndependent.of_comp q.subtype
    change LinearIndependent k (fun i => F (v + t • w) (d i))
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      using hlin
  simpa only [Fintype.card_fin] using hu.fintype_card_le_finrank

/-- Simultaneous open conditions for a finite family of linear pencils. -/
theorem choose (M : ℕ) (F : ℕ → T →ₗ[k] A →ₗ[k] T) :
    ∃ v : T, ∀ i ≤ M, ∀ w,
      finrank k (LinearMap.range (F i w)) ≤ finrank k (LinearMap.range (F i v)) := by
  classical
  induction M with
  | zero =>
      obtain ⟨v, hv⟩ := exists_max_finrank (F 0)
      refine ⟨v, ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      exact hv
  | succ M ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := exists_max_finrank (F (M + 1))
      let s : Set k :=
        ⋃ i : Fin (M + 1), rankDrop (F i.val) v (w - v)
      have hs : s.Finite := by
        exact Set.finite_iUnion
          (fun i : Fin (M + 1) => finite_rankDrop (F i.val) v (w - v))
      let u := rankDrop (F (M + 1)) w (w - v)
      have hu : u.Finite := finite_rankDrop (F (M + 1)) w (w - v)
      have hfin : (s ∪ (fun t : k => t + 1) '' u).Finite :=
        hs.union (hu.image (fun t : k => t + 1))
      obtain ⟨t, ht⟩ := hfin.exists_notMem
      refine ⟨v + t • (w - v), ?_⟩
      intro i hi z
      rcases lt_or_eq_of_le hi with hlt | heq
      · refine (hv i (Nat.le_of_lt_succ hlt) z).trans ?_
        by_contra hbad
        apply ht
        apply Or.inl
        exact Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, hbad⟩
      · subst i
        refine (hw z).trans ?_
        by_contra hbad
        apply ht
        apply Or.inr
        refine ⟨t - 1, ?_, sub_add_cancel t 1⟩
        change ¬ finrank k (LinearMap.range (F (M + 1) w)) ≤
          finrank k (LinearMap.range (F (M + 1) (w + (t - 1) • (w - v))))
        have hline : w + (t - 1) • (w - v) = v + t • (w - v) := by
          rw [sub_smul, one_smul]
          abel
        rw [hline]
        exact hbad

/-- Pointwise maximality lifts vanishing on the chosen vector to an operator
identity for two commuting kernel factors. -/
theorem lift_zero (ρ : A →ₐ[k] End k T) (hρ : Function.Injective ρ)
    (x : A) (b : ℕ) (v : T)
    (F : T →ₗ[k] A →ₗ[k] T) (he : ∀ w a, F w a = ρ (x^b * a) w)
    (hm : ∀ w, finrank k (LinearMap.range (F w)) ≤ finrank k (LinearMap.range (F v)))
    (a c : A) (ha : F v a = 0) (hc : F v c = 0) :
    x^b * a * c = 0 := by
  apply hρ
  rw [map_zero, mul_comm (x ^ b * a) c, map_mul]
  apply LinearMap.ext
  intro w
  change ρ c (ρ (x ^ b * a) w) = 0
  rw [← he w a]
  have hmem : F w a ∈ LinearMap.range (F v) := by
    apply MaxRank.map_ker_le_range_of_max_finrank F v hm w
    exact ⟨a, LinearMap.mem_ker.mpr ha, rfl⟩
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hmem
  rw [← hu, he v u]
  have hcomm : ρ c * ρ (x ^ b * u) = ρ u * ρ (x ^ b * c) := by
    rw [← map_mul, ← map_mul]
    apply congrArg ρ
    ac_rfl
  change (ρ c * ρ (x ^ b * u)) v = 0
  rw [hcomm]
  change ρ u (ρ (x ^ b * c) v) = 0
  rw [← he v c, hc, map_zero]

end RankCriteria.NilChoice

end
