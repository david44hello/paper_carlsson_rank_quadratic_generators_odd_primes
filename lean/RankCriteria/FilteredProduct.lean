-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordIdeal

@[expose] public section
noncomputable section

namespace RankCriteria.FilteredProduct

open Module

variable {p : ℕ} [Fact p.Prime] {R C k ι : Type*}
    [CommRing R] [Algebra (ZMod p) R] [AddCommGroup C] [Module (ZMod p) C]
    [Module R C] [IsScalarTower (ZMod p) R C] [Field k] [Algebra (ZMod p) k]

theorem product (J : Ideal R) (y : ι → J)
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (B : (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k))
    (hB : ∀ f g i c, B f g ((1 + (y i).val) • c) =
      B (f.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p)))
        (g.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p))) c)
    (f g : C →ₗ[ZMod p] k) (a b : ℕ)
    (hf : ∀ r ∈ J^(a+1), ∀ c, f (r • c) = 0)
    (hg : ∀ r ∈ J^(b+1), ∀ c, g (r • c) = 0) :
    ∀ r ∈ J^(a+b+1), ∀ c, B f g (r • c) = 0 := by
  let kill (m : ℕ) (u : C →ₗ[ZMod p] k) : Prop :=
    ∀ r ∈ J ^ m, ∀ x : C, u (r • x) = 0
  let T : R → (C →ₗ[ZMod p] C) :=
    fun r => (r • (1 : End R C)).restrictScalars (ZMod p)
  have hT (r : R) (x : C) : T r x = r • x := by
    rfl
  have hshift (u : C →ₗ[ZMod p] k) (r : R) :
      u.comp (T (1 + r)) = u + u.comp (T r) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hT, add_smul,
      one_smul, map_add]
  have hstep (u v : C →ₗ[ZMod p] k) (i : ι) (x : C) :
      B u v ((y i).val • x) =
        B (u.comp (T (y i).val)) (v.comp (T (1 + (y i).val))) x +
          B u (v.comp (T (y i).val)) x := by
    have h := hB u v i x
    change B u v ((1 + (y i).val) • x) =
      B (u.comp (T (1 + (y i).val))) (v.comp (T (1 + (y i).val))) x at h
    rw [add_smul, one_smul, map_add] at h
    refine add_left_cancel (h.trans ?_)
    simp only [hshift, map_add, LinearMap.add_apply]
    abel
  have zero_of_kill (u : C →ₗ[ZMod p] k) (hu : kill 0 u) : u = 0 := by
    apply LinearMap.ext
    intro x
    have hone : (1 : R) ∈ J ^ 0 := by
      simp [Ideal.one_eq_top]
    simpa using hu 1 hone x
  have lower (m : ℕ) (u : C →ₗ[ZMod p] k) (hu : kill (m + 1) u)
      (i : ι) : kill m (u.comp (T (y i).val)) := by
    intro r hr x
    rw [LinearMap.comp_apply, hT, ← mul_smul]
    apply hu
    rw [pow_succ']
    exact Ideal.mul_mem_mul (y i).property hr
  have preserve (m : ℕ) (u : C →ₗ[ZMod p] k) (hu : kill m u)
      (i : ι) : kill m (u.comp (T (1 + (y i).val))) := by
    intro r hr x
    rw [LinearMap.comp_apply, hT, ← mul_smul]
    exact hu _ ((J ^ m).mul_mem_left _ hr) x
  have word_mem (l : List ι) :
      (l.map fun i => (y i).val).prod ∈ J ^ l.length := by
    induction l with
    | nil =>
      simp [Ideal.one_eq_top]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact Ideal.mul_mem_mul (y i).property ih
  have lift_kill (m : ℕ) (u : C →ₗ[ZMod p] k)
      (hu : ∀ i : ι, kill m (u.comp (T (y i).val))) :
      kill (m + 1) u := by
    intro r hr x
    have hw : ∀ (l : List ι), l.length = m + 1 → ∀ v : C,
        (l.map fun i => (y i).val).prod • v ∈ LinearMap.ker u := by
      intro l hl v
      cases l with
      | nil =>
        simp at hl
      | cons i l =>
        have ht : l.length = m := Nat.succ.inj hl
        have hp := word_mem l
        rw [ht] at hp
        rw [LinearMap.mem_ker, List.map_cons, List.prod_cons, mul_smul]
        exact hu i _ hp v
    apply LinearMap.mem_ker.mp
    apply WordIdeal.spanning J y hy (m + 1) (LinearMap.ker u) hw
    exact Submodule.smul_mem_smul hr
      (show x ∈ (⊤ : Submodule R C) from trivial)
  have zero_case (n s t : ℕ) (u v : C →ₗ[ZMod p] k)
      (hu : kill s u) (hv : kill t v) (hz : s = 0 ∨ t = 0) :
      kill n (B u v) := by
    intro r hr x
    rcases hz with hs | ht
    · subst s
      rw [zero_of_kill u hu]
      simp
    · subst t
      rw [zero_of_kill v hv]
      simp
  have main (n : ℕ) : ∀ (s t : ℕ) (u v : C →ₗ[ZMod p] k),
      kill s u → kill t v → s + t ≤ n + 1 → kill n (B u v) := by
    induction n with
    | zero =>
      intro s t u v hu hv hst
      exact zero_case 0 s t u v hu hv (by omega)
    | succ n ih =>
      intro s t u v hu hv hst
      cases s with
      | zero =>
        exact zero_case (n + 1) 0 t u v hu hv (Or.inl rfl)
      | succ s =>
        cases t with
        | zero =>
          exact zero_case (n + 1) (s + 1) 0 u v hu hv (Or.inr rfl)
        | succ t =>
          apply lift_kill n (B u v)
          intro i
          have h₁ := ih s (t + 1)
            (u.comp (T (y i).val)) (v.comp (T (1 + (y i).val)))
            (lower s u hu i) (preserve (t + 1) v hv i) (by omega)
          have h₂ := ih (s + 1) t u (v.comp (T (y i).val))
            hu (lower t v hv i) (by omega)
          intro r hr x
          rw [LinearMap.comp_apply, hT, hstep, h₁ r hr x, h₂ r hr x, add_zero]
  exact main (a + b + 1) (a + 1) (b + 1) f g hf hg (by omega)

end RankCriteria.FilteredProduct

end
