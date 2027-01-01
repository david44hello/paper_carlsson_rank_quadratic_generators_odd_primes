-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.BlockUpper
public import RankCriteria.RowSpan

@[expose] public section
noncomputable section

namespace RankCriteria.BlockLowering

open Module

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
variable {P j r L u b : ℕ}
variable {Z : Type*} [AddCommGroup Z] [Module k Z]
open TraceWord Survival SegmentCount
variable {I Y D Γ : Type*} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    [AddCommGroup D] [Module k D] {n : ℕ}

private theorem pos (z : Fin r) (a : List (Fin r ⊕ I)) (h : Sum.inl z ∈ a) :
    0 < cost (outside Sum.isLeft) a := by
  induction a with
  | nil => simp at h
  | cons i a ih =>
    simp only [List.mem_cons] at h
    change 0 < outside Sum.isLeft i + cost (outside Sum.isLeft) a
    rcases h with h | h
    · subst i; simp [outside]
    · have := ih h
      omega

theorem combine {B : Type*} [AddCommGroup B] [Module k B]
    [Fact (P+1).Prime] [CharP k (P+1)]
    (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : (Fin r ⊕ I) → End k V) (G : (Fin r ⊕ I) → End k W)
    (hc : ∀ a b, Commute (g a) (g b))
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (U : Fin s → Set V) (hs : ∀ i x, x ∈ U i → ∀ a, g a x ∈ U i)
    (l : List (Fin r ⊕ I)) (w : Fin s → List (Fin r ⊕ I)) (v : Fin s → V) (hv : ∀ i, v i ∈ U i)
    (R : W →ₗ[k] Z)
    (hn : R (operator G l (M (fun i => operator g (w i) (v i)))) ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin s), (∀ i, (σ i).val / P = i.val / P) →
      R (operator G l (M (fun i => operator g (w (σ i)) (v (σ i))))) =
        (Equiv.Perm.sign σ : ℤ) • R (operator G l (M (fun i => operator g (w i) (v i)))))
    (hp : 2 ≤ P)
    (hl : l.length = (s+j)*P) (hout : cost (outside Sum.isLeft) l ≤ r*P)
    (hw : ∑ i, (w i).length = L)
    (htop : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), operator g a x ≠ 0 →
      a.length ≤ P+1)
    (hactive : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      operator g a x ≠ 0 → i.val < u)
    (S : Submodule k Y) (y : Fin r → Y) (hspan : S = Submodule.span k (Set.range y))
    (π : Fin r → Y →ₗ[k] B) (ψ : B →ₗ[k] V)
    (hdim : finrank k ↥(⨆ z, S.map (π z)) ≤ b)
    (hlower : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      2 ≤ cost (inside Sum.isLeft) a → operator g a x ≠ 0 →
      ∃ z : Fin r, Sum.inl z ∈ a ∧ ∃ y ∈ S, operator g a x = ψ (π z y))
    (hb : b ≤ r^2) (hj : 1 ≤ j) (hr : r ≤ finrank k Y) :
    j*P+L ≤ u ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u b ∧
    j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (r^2) ∧
    (∀ c : ℕ, 0 < c → u+j ≤ c*P →
      (Real.sqrt (1+4*(c:ℝ)*((j:ℝ)*P+L-(L:ℝ)/P))-1)/(2*c) ≤ (finrank k Y:ℝ)) ∧
    (∀ a, u = min a s → j*P ≤ a ∧ j*P^3 ≤ (a+P-1)*(P-1)*(finrank k Y)^2 + P^2*finrank k Y) := by
  let A := ⨆ z, S.map (π z)
  have hA : Module.Finite k A := by
    unfold A
    rw [RowSpan.images π S y hspan]
    exact Module.Finite.span_of_finite _ (Set.finite_range _)
  have hdim' : finrank k (A.map ψ) ≤ b := (Submodule.finrank_map_le _ _).trans hdim
  refine BlockUpper.estimates M g G hc he U hs l w v hv R hn hperm Sum.isLeft hp hl hout hw
    ?_ (A.map ψ) hdim' ?_ hactive hb hj _ hr
  · intro i x hx a hn'
    have ht := htop i _ hx a hn'
    refine ⟨ht,?_⟩
    have htotal := total Sum.isLeft a
    by_contra! hbig
    obtain ⟨z,hz,_⟩ := hlower i x hx a (by omega) (by omega) hn'
    have := pos z a hz
    omega
  · intro i x hx a ha hy
    by_cases h : operator g a x = 0
    · rw [h]; exact Submodule.zero_mem _
    obtain ⟨z,_,u',hu,heq⟩ := hlower i x hx a ha hy h
    exact ⟨π z u',Submodule.mem_iSup_of_mem z ⟨u',hu,rfl⟩,heq.symm⟩

end RankCriteria.BlockLowering

end
