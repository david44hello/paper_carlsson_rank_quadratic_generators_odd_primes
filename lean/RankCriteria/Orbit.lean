-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.Orbit

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

private theorem primeField_val (p : ℕ) [Fact p.Prime] [CharP k p]
    (i : ZMod p) :
    (i.val : k) = (ZMod.castHom (dvd_refl p) k) i := by
  calc
    (i.val : k) = (ZMod.castHom (dvd_refl p) k) (i.val : ZMod p) :=
      (map_natCast (ZMod.castHom (dvd_refl p) k) i.val).symm
    _ = _ := by rw [ZMod.natCast_zmod_val]

/-- A translate of the prime field has p distinct elements. -/
theorem translate (p : ℕ) [Fact p.Prime] [CharP k p] (a : k) :
    Function.Injective (fun i : ZMod p => a + (i.val : k)) := by
  intro i j hij
  change a + (i.val : k) = a + (j.val : k) at hij
  rw [primeField_val p i, primeField_val p j] at hij
  exact (ZMod.castHom (dvd_refl p) k).injective (add_left_cancel hij)

private def orbitSet (p : ℕ) [Fact p.Prime] [DecidableEq k] (a : k) :
    Finset k :=
  Finset.univ.image (fun i : ZMod p => a + (i.val : k))

private theorem mem_orbitSet (p : ℕ) [Fact p.Prime] [DecidableEq k]
    (a : k) : a ∈ orbitSet p a := by
  unfold orbitSet
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩

private theorem mem_orbitSet_add_iff (p : ℕ) [Fact p.Prime] [CharP k p]
    [DecidableEq k] (a x : k) (i : ZMod p) :
    x + (i.val : k) ∈ orbitSet p a ↔ x ∈ orbitSet p a := by
  have hadd (y : k) (j : ZMod p) (hy : y ∈ orbitSet p a) :
      y + (j.val : k) ∈ orbitSet p a := by
    unfold orbitSet at hy ⊢
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨l + j, Finset.mem_univ _, ?_⟩
    simp only [primeField_val p, map_add, add_assoc]
  refine ⟨fun h => ?_, hadd x i⟩
  simpa only [primeField_val p, map_neg, add_neg_cancel_right] using
    hadd _ (-i) h

private theorem orbitSet_subset (p : ℕ) [Fact p.Prime] [DecidableEq k]
    (f : k → ℕ)
    (hper : ∀ (a : k) (i : ZMod p), f a = f (a + (i.val : k)))
    (s : Finset k) (hs : ∀ a, f a ≠ 0 → a ∈ s)
    (a : k) (ha : f a ≠ 0) :
    orbitSet p a ⊆ s := by
  intro x hx
  unfold orbitSet at hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  apply hs
  rw [← hper a i]
  exact ha

private theorem sum_orbitSet (p : ℕ) [Fact p.Prime] [CharP k p]
    [DecidableEq k] (f : k → ℕ)
    (hper : ∀ (a : k) (i : ZMod p), f a = f (a + (i.val : k)))
    (a : k) :
    ∑ x ∈ orbitSet p a, f x = p * f a := by
  unfold orbitSet
  rw [Finset.sum_image (translate p a).injOn]
  calc
    _ = ∑ _i : ZMod p, f a :=
      Finset.sum_congr rfl fun i _ => (hper a i).symm
    _ = p * f a := by simp [ZMod.card]

/-- If multiplicities are constant under translation and individually divisible
by d, each complete coset contributes a multiple of p*d. -/
theorem orbit_sum (p d : ℕ) [Fact p.Prime] [CharP k p] (f : k → ℕ)
    (hper : ∀ (a : k) (i : ZMod p), f a = f (a + (i.val : k)))
    (hd : ∀ a, d ∣ f a) (s : Finset k) (hs : ∀ a, f a ≠ 0 → a ∈ s) :
    p * d ∣ ∑ a ∈ s, f a := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : ∃ a ∈ s, f a ≠ 0
    · obtain ⟨a, ha, hfa⟩ := h
      have ht : orbitSet p a ⊆ s :=
        orbitSet_subset p f hper s hs a hfa
      have hlt : s \ orbitSet p a ⊂ s := by
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro hsub
        exact (Finset.mem_sdiff.mp (hsub ha)).2 (mem_orbitSet p a)
      let g : k → ℕ := fun x => if x ∈ orbitSet p a then 0 else f x
      have hgp (x : k) (i : ZMod p) :
          g x = g (x + (i.val : k)) := by
        simp only [g, mem_orbitSet_add_iff p a x i, hper x i]
      have hgd (x : k) : d ∣ g x := by
        by_cases hx : x ∈ orbitSet p a
        · simp [g, hx]
        · simpa only [g, ite_eq_right hx] using hd x
      have hgs (x : k) (hx : g x ≠ 0) :
          x ∈ s \ orbitSet p a := by
        by_cases hm : x ∈ orbitSet p a
        · simp [g, hm] at hx
        · have hfx : f x ≠ 0 := by
            simpa only [g, ite_eq_right hm] using hx
          exact Finset.mem_sdiff.mpr ⟨hs x hfx, hm⟩
      have hrest := ih (s \ orbitSet p a) hlt g hgp hgd hgs
      have heq :
          (∑ x ∈ s \ orbitSet p a, g x) =
            ∑ x ∈ s \ orbitSet p a, f x := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        exact ite_eq_right (Finset.mem_sdiff.mp hx).2
      rw [heq] at hrest
      rw [← Finset.sum_sdiff ht, sum_orbitSet p f hper a]
      exact dvd_add hrest (mul_dvd_mul (dvd_refl p) (hd a))
    · have hzero : ∀ x ∈ s, f x = 0 := by
        intro x hx
        by_contra hne
        exact h ⟨x, hx, hne⟩
      rw [Finset.sum_eq_zero hzero]
      exact dvd_zero _

private theorem sum_count_eq_card {α : Type*} [DecidableEq α]
    (s : Finset α) (m : Multiset α) (hm : ∀ x ∈ m, x ∈ s) :
    (∑ x ∈ s, m.count x) = m.card := by
  revert hm
  refine Multiset.induction_on m ?_ ?_
  · intro _
    simp
  · intro a t ih ht
    have ha : a ∈ s := ht a (by simp)
    have hsub : ∀ x ∈ t, x ∈ s := by
      intro x hx
      exact ht x (by simp [hx])
    have hone : (∑ x ∈ s, if x = a then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp
      · intro x _ hxa
        exact ite_eq_right hxa
    calc
      _ = ∑ x ∈ s, (t.count x + if x = a then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases h : x = a
        · subst x
          simp
        · simp [h]
      _ = (a ::ₘ t).card := by
        rw [Finset.sum_add_distrib, ih hsub, hone, Multiset.card_cons]

/-- Divisibility and the uniform multiplicity bound over an algebraically closed field. -/
theorem multiplicities [IsAlgClosed k] (p d : ℕ) [Fact p.Prime] [CharP k p]
    (P : End k T)
    (hper : ∀ (a : k) (i : ZMod p), P.charpoly.rootMultiplicity a =
      P.charpoly.rootMultiplicity (a + (i.val : k)))
    (hd : ∀ a, d ∣ finrank k (P.maxGenEigenspace a)) :
    p * d ∣ finrank k T ∧
      ∀ a, p * finrank k (P.maxGenEigenspace a) ≤ finrank k T := by
  classical
  have hdim (a : k) :
      finrank k (P.maxGenEigenspace a) = P.charpoly.rootMultiplicity a := by
    exact LinearMap.finrank_maxGenEigenspace_eq P a
  have hcard : P.charpoly.roots.card = P.charpoly.natDegree :=
    (IsAlgClosed.splits P.charpoly).natDegree_eq_card_roots.symm
  have hsum :
      (∑ a ∈ P.charpoly.roots.toFinset, P.charpoly.rootMultiplicity a) =
        finrank k T := by
    calc
      _ = ∑ a ∈ P.charpoly.roots.toFinset, P.charpoly.roots.count a := by
        simp only [Polynomial.count_roots]
      _ = P.charpoly.roots.card := by
        apply sum_count_eq_card
        intro x hx
        exact Multiset.mem_toFinset.mpr hx
      _ = P.charpoly.natDegree := hcard
      _ = finrank k T := LinearMap.charpoly_natDegree P
  have hs : ∀ a, P.charpoly.rootMultiplicity a ≠ 0 →
      a ∈ P.charpoly.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, Polynomial.count_roots]
    exact Nat.pos_of_ne_zero ha
  simp only [hdim] at hd ⊢
  constructor
  · rw [← hsum]
    exact orbit_sum p d P.charpoly.rootMultiplicity hper hd
      P.charpoly.roots.toFinset hs
  · intro a
    by_cases ha : P.charpoly.rootMultiplicity a = 0
    · simp [ha]
    · have hsub := orbitSet_subset p P.charpoly.rootMultiplicity hper
        P.charpoly.roots.toFinset hs a ha
      rw [← hsum, ← sum_orbitSet p P.charpoly.rootMultiplicity hper a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Nat.zero_le _)

end RankCriteria.Orbit

end
