-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Division

@[expose] public section
noncomputable section

namespace RankCriteria.DividedLift

open Module

open Division
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

private lemma solve_division {J : Ideal R} {x : J} (hx : Generates J W x)
    (s : J) (w : W) : ∃ v : W, x.val • v = s.val • w := by
  unfold Generates at hx
  have h : s.val • w ∈ LinearMap.range (mulBy W x.val) := by
    rw [hx]
    exact Submodule.smul_mem_smul s.property
      (show w ∈ (⊤ : Submodule R W) from Submodule.mem_top)
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp h
  exact ⟨v, hv⟩

theorem lift (J : Ideal R) (q : ℕ) (x : J) (hx : Generates J W x)
    (B : J →ₗ[R] End R (T J q W)) (hB : Divides J q W x B)
    (l : List J) (w : W) :
    ∃ v : W, (l.map B).prod (proj J q W w) = proj J q W v ∧
      x.val ^ l.length • v = (l.map Subtype.val).prod • w := by
  induction l with
  | nil =>
    refine ⟨w, ?_, ?_⟩
    · rfl
    · simp
  | cons s l ih =>
    obtain ⟨v, hv, he⟩ := ih
    obtain ⟨u, hu⟩ := solve_division hx s v
    refine ⟨u, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons]
      change B s ((l.map B).prod (proj J q W w)) = proj J q W u
      rw [hv]
      exact hB s v u hu
    · rw [List.length_cons, List.map_cons, List.prod_cons, pow_succ,
        mul_smul, hu, smul_comm (x.val ^ l.length) s.val v, he, mul_smul]

theorem recover (J : Ideal R) (q : ℕ) (x : J) (hx : Generates J W x)
    (B : J →ₗ[R] End R (T J q W)) (hB : Divides J q W x B)
    (a : ℕ) (ha : q ≤ a) :
    ∃ ψ : T J q W →ₗ[R] W, (∀ w, ψ (proj J q W w) = x.val ^ a • w) ∧
      ∀ l : List J, l.length ≤ a → ∀ w : W,
        ψ ((l.map B).prod (proj J q W w)) =
          (x.val ^ (a-l.length) * (l.map Subtype.val).prod) • w := by
  let ψ : T J q W →ₗ[R] W :=
    (mulBy W (x.val ^ (a - q))).comp (output J q W x)
  have hψ : ∀ w : W, ψ (proj J q W w) = x.val ^ a • w := by
    intro w
    change x.val ^ (a - q) • (x.val ^ q • w) = x.val ^ a • w
    rw [← mul_smul, ← pow_add, Nat.sub_add_cancel ha]
  refine ⟨ψ, hψ, ?_⟩
  intro l hl w
  obtain ⟨v, hv, he⟩ := lift J q x hx B hB l w
  rw [hv, hψ, mul_smul, ← he, ← mul_smul, ← pow_add, Nat.sub_add_cancel hl]

end RankCriteria.DividedLift

end
