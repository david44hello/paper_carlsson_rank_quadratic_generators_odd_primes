-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.WordLevel
public import RankCriteria.Grouped

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicShort

open Module

open WordLevel Grouped
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable {T C : Type*} [CommRing T] [Algebra k T] [CommRing C] [Algebra k C]

private lemma annihilate (x : R) (B : L →ₗ[k] R) (ψ : V →ₗ[k] W)
    (hk : ∀ z, ψ z = 0 → ψ (x • z) = 0)
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0)
    (u : V) (hu : ψ u = 0) (l : List L) (n : ℕ) (hn : l.length ≤ n) :
    ψ ((x^n * (l.map B).prod) • u) = 0 := by
  induction l generalizing n with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one]
    clear hn
    induction n with
    | zero => simpa using hu
    | succ n ih => rw [pow_succ',mul_smul]; exact hk _ ih
  | cons a l ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [List.map_cons,List.prod_cons,pow_succ',mul_mul_mul_comm,mul_smul]
      exact hy a _ (ih n (by omega))

theorem vanish (x : R) (B : L →ₗ[k] R) (ψ : V →ₗ[k] W)
    (hk : ∀ z, ψ z = 0 → ψ (x • z) = 0)
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0)
    (u : V) (hu : ψ u = 0) (π : R →ₐ[k] T)
    (A : T →ₗ[k] V) (ha : ∀ r, A (π r) = r • u) :
    ∀ i, level (π x) (π.toLinearMap.comp B) (2^i) ≤
      LinearMap.ker (shift (ψ.comp A) (π x) i) := by
  intro i
  unfold level
  apply Submodule.span_le.mpr
  rintro _ ⟨l,a,hl,rfl⟩
  change ψ (A (π x ^ (2^i) * (π x ^ a * (l.map (π ∘ B)).prod))) = 0
  rw [← mul_assoc,← pow_add,← List.map_map,← map_list_prod,← map_pow,← map_mul,ha]
  exact annihilate x B ψ hk hy u hu l _ (by omega)

end RankCriteria.CyclicShort

end
