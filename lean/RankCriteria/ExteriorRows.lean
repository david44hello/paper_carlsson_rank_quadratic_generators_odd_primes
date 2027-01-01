-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.ExteriorRows

open Module

variable {k G I : Type*} [Field k] [AddCommGroup G] [Module k G] {r n : ℕ}

private theorem erase_terms {A : Type*} (E : List A → G →ₗ[k] k) (f : A → G)
    (P Q : A → Prop) (h : ∀ a, Q a → P a)
    (hv : ∀ x, Q x → ∀ l : List A, (∀ a ∈ l, P a) → E l (f x) = 0)
    (pre xs : List A) (hp : ∀ a ∈ pre, P a) (hq : ∀ a ∈ xs, Q a) :
    boundary E f pre xs = 0 := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have hx := hq x (by simp)
    have ht : ∀ a ∈ xs, Q a := fun a ha => hq a (List.mem_cons_of_mem _ ha)
    rw [boundary, hv x hx, ih, sub_zero]
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hp a ha
      · obtain rfl := List.mem_singleton.mp ha
        exact h _ hx
    · exact ht
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hp a ha
      · exact h _ (ht _ ha)

private theorem earlier (σ : Fin r → Fin n) (F : Fin n → (Fin r ⊕ I) → G)
    (E : List (Fin r ⊕ I) → G →ₗ[k] k)
    (i : Fin n) (hs : ∀ b, σ b < i → ∀ l : List (Fin r ⊕ I),
      (∀ x ∈ l, (σ b).val < level σ x) → E l (F (σ b) (.inl b)) = 0)
    (hflag : ∀ i x, (i : Fin n).val < level σ (x : Fin r ⊕ I) →
      F i x ∈ prior k σ F i)
    (x : Fin r ⊕ I) (hx : i.val < level σ x)
    (l : List (Fin r ⊕ I)) (hl : ∀ a ∈ l, i.val ≤ level σ a) :
    E l (F i x) = 0 := by
  have hsub : prior k σ F i ≤ LinearMap.ker (E l) := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨b,hb,rfl⟩
    exact LinearMap.mem_ker.mpr (hs b hb l (fun a ha => lt_of_lt_of_le hb (hl a ha)))
  exact LinearMap.mem_ker.mp (hsub (hflag i x hx))

/-- The induction uses the equation with the newly removed coordinate
in front. Every other term tests an earlier row in its vanishing range. -/
theorem vanishing (σ : Fin r → Fin n) (F : Fin n → (Fin r ⊕ I) → G)
    (E : List (Fin r ⊕ I) → G →ₗ[k] k)
    (hflag : ∀ i x, (i : Fin n).val < level σ (x : Fin r ⊕ I) →
      F i x ∈ prior k σ F i)
    (hc : ∀ i xs, boundary E (F i) [] xs = 0)
    (b : Fin r) (l : List (Fin r ⊕ I)) (hl : ∀ x ∈ l, (σ b).val < level σ x) :
    E l (F (σ b) (.inl b)) = 0 := by
  generalize hi : σ b = i at *
  induction i using WellFoundedLT.induction generalizing b l with
  | ind i ih =>
    have hs : ∀ c, σ c < i → ∀ m : List (Fin r ⊕ I),
        (∀ x ∈ m, (σ c).val < level σ x) → E m (F (σ c) (.inl c)) = 0 :=
      fun c hci m hm => ih (σ c) hci c m rfl hm
    have hz := erase_terms E (F i) (fun x => i.val ≤ level σ x)
      (fun x => i.val < level σ x) (fun _ h => h.le)
      (earlier σ F E i hs hflag) [.inl b] l (by simp [level, hi]) hl
    have eq := hc i (.inl b :: l)
    rw [boundary, List.nil_append, List.nil_append, hz, sub_zero] at eq
    exact eq

theorem symmetry (σ : Fin r → Fin n) (F : Fin n → (Fin r ⊕ I) → G)
    (E : List (Fin r ⊕ I) → G →ₗ[k] k)
    (hflag : ∀ i x, (i : Fin n).val < level σ (x : Fin r ⊕ I) →
      F i x ∈ prior k σ F i)
    (hc : ∀ i xs, boundary E (F i) [] xs = 0)
    (a b : Fin r) (hab : σ a = σ b) (l : List (Fin r ⊕ I))
    (hl : ∀ x ∈ l, (σ b).val < level σ x) :
    E (.inl a :: l) (F (σ b) (.inl b)) =
      E (.inl b :: l) (F (σ a) (.inl a)) := by
  have hs := fun c (_ : σ c < σ b) => vanishing σ F E hflag hc c
  have hz := erase_terms E (F (σ b)) (fun x => (σ b).val ≤ level σ x)
    (fun x => (σ b).val < level σ x) (fun _ h => h.le)
    (earlier σ F E (σ b) hs hflag) [.inl b, .inl a] l
    (by simp [level, hab]) hl
  have eq := hc (σ b) (.inl b :: .inl a :: l)
  simp only [boundary, List.nil_append, List.cons_append, hz, sub_zero] at eq
  rw [hab]
  exact sub_eq_zero.mp eq

end RankCriteria.ExteriorRows

end
