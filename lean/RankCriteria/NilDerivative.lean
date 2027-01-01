-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.NilCoeff
public import RankCriteria.NilPolynomial

@[expose] public section
noncomputable section

namespace RankCriteria.NilDerivative

open Module

variable {k A T : Type*} [Field k] [Infinite k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

def act (f : A →ₗ[k] T) (x : A) (b : ℕ) : A →ₗ[k] T :=
  f.comp (LinearMap.mul k A (x ^ b))

def Maximal (f : A →ₗ[k] T) (I : Ideal A) (b : ℕ) (x : A) : Prop :=
  ∀ y ∈ I, finrank k (LinearMap.range (act f y b)) ≤ finrank k (LinearMap.range (act f x b))

/-- Differentiate the vanishing identity on the open set of maximal rank.
An extra kernel factor eliminates every differentiated lift. -/
theorem descend (f : A →ₗ[k] T) (I : Ideal A) (b : ℕ)
    (hc : ∀ n : ℕ, 0 < n → n ≤ b → (n : k) ≠ 0)
    (hbase : ∀ x ∈ I, Maximal f I b x →
      ∀ a c, f (x^b * a) = 0 → f (x^b * c) = 0 → x^b * a * c = 0)
    (i : ℕ) (hi : i ≤ b) (x : A) (hx : x ∈ I) (hm : Maximal f I b x)
    (a : Fin (i+2) → A) (ha : ∀ j, f (x^b * a j) = 0) :
    ∀ w ∈ I^i, x^(b-i) * (∏ j, a j) * w = 0 := by
  classical
  revert hi x hx hm a ha
  induction i with
  | zero =>
    intro _ x hx hm a ha w _
    have h := hbase x hx hm (a 0) (a (Fin.succ 0)) (ha 0) (ha (Fin.succ 0))
    rw [Nat.sub_zero, Fin.prod_univ_succ, Fin.prod_univ_succ,
      ← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]
  | succ i ih =>
    intro hi x hx hm a ha z hz
    have hlt : i < b := hi
    have hi' : i ≤ b := hlt.le
    have hn : 0 < b - i := Nat.sub_pos_of_lt hlt
    rw [pow_succ'] at hz
    let J : Ideal A :=
      LinearMap.ker (LinearMap.mul A A (x ^ (b - (i + 1)) * (∏ j, a j)))
    suffices h : I * I ^ i ≤ J from h hz
    refine Ideal.mul_le.mpr ?_
    intro y hy w hw
    change x ^ (b - (i + 1)) * (∏ j, a j) * (y * w) = 0
    let F : k → A →ₗ[k] T := fun t => act f (x + t • y) b
    have hF0 : F 0 = act f x b := by
      simp [F]
    have hmem (t : k) : x + t • y ∈ I := by
      rw [Algebra.smul_def]
      exact I.add_mem hx (I.mul_mem_left _ hy)
    have hpoly : ∀ c : A, ∀ l : Dual k T,
        ∃ P : Polynomial k, ∀ t, l (F t c) = P.eval t := by
      intro c l
      exact NilPolynomial.power_family f x y c b l
    have hr (t : k) :
        finrank k (LinearMap.range (F t)) ≤ finrank k (LinearMap.range (F 0)) := by
      rw [hF0]
      exact hm _ (hmem t)
    obtain ⟨s, hs, hrank, hlift⟩ := NilPolynomial.lift F hpoly hr
    have hsections (j : Fin (i + 2)) :
        ∃ P : Polynomial A, P.coeff 0 = a j.succ ∧
          ∀ t ∉ s, F t (P.eval (algebraMap k A t)) = 0 := by
      apply hlift (a j.succ)
      rw [hF0]
      exact ha j.succ
    choose P hzero heval using hsections
    have hh (t : k) (ht : t ∉ s) :
        (x + t • y) ^ (b - i) * (∏ j, (P j).eval (algebraMap k A t)) * w = 0 := by
      have hm' : Maximal f I b (x + t • y) := by
        intro v hv
        change finrank k (LinearMap.range (act f v b)) ≤
          finrank k (LinearMap.range (F t))
        rw [hrank t ht, hF0]
        exact hm v hv
      exact ih hi' (x + t • y) (hmem t) hm'
        (fun j => (P j).eval (algebraMap k A t))
        (fun j => heval j t ht) w hw
    have hder (j : Fin (i + 2)) :
        x ^ (b - i) * a 0 * (∏ l ∈ Finset.univ.erase j, (P l).coeff 0) * w = 0 := by
      let c : Fin (i + 2) → A := fun l => if l = j then a 0 else a l.succ
      have hc' (l : Fin (i + 2)) : f (x ^ b * c l) = 0 := by
        by_cases hlj : l = j
        · simpa only [c, if_pos hlj] using ha 0
        · simpa only [c, if_neg hlj] using ha l.succ
      have h := ih hi' x hx hm c hc' w hw
      have he : (∏ l ∈ Finset.univ.erase j, c l) =
          ∏ l ∈ Finset.univ.erase j, (P l).coeff 0 := by
        refine Finset.prod_congr rfl ?_
        intro l hl
        rw [hzero l]
        exact if_neg (Finset.mem_erase.mp hl).1
      have hj : c j = a 0 := if_pos rfl
      rw [← Finset.prod_erase_mul _ c (Finset.mem_univ j), he, hj,
        mul_comm _ (a 0), ← mul_assoc] at h
      exact h
    have h := NilCoeff.first_order x y w (a 0) (b - i) hn
      (hc (b - i) hn (Nat.sub_le b i)) P s hs hh hder
    simp only [hzero] at h
    rw [Fin.prod_univ_succ, ← mul_assoc _ (a 0) _, ← Nat.sub_sub]
    exact h

end RankCriteria.NilDerivative

end
