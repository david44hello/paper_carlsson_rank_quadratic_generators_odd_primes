-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SlotMaps
public import RankCriteria.TensorEntry

@[expose] public section
noncomputable section

namespace RankCriteria.TensorEvaluation

open Module

open SlotMaps TensorEntry
variable {p : ℕ} [Fact p.Prime] {A Γ C D : Type*} [Fintype A]
    [AddCommGroup C] [Module (ZMod p) C] [AddCommGroup D] [Module (ZMod p) D]

private lemma rotation_sign (hp : Odd p) (n : ℕ) (a : ZMod p → ℕ)
    (ha : ∀ j, a j = n) :
    (-1 : ZMod p) ^ (a (-1) * ∑ j ∈ Finset.univ.erase (-1), a j) = 1 := by
  have hc : (Finset.univ.erase (-1 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hs : (∑ j ∈ Finset.univ.erase (-1 : ZMod p), a j) = (p - 1) * n := by
    simp only [ha, Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_id]
  obtain ⟨m, hm⟩ := hp
  have hm' : p - 1 = 2 * m := by omega
  rw [ha (-1), hs, hm',
    show n * (2 * m * n) = 2 * (n * m * n) by ring, pow_mul]
  simp [pow_two]

private lemma power_mulVec_prod (t : Matrix A A (ZMod p))
    (z : ZMod p → A → ZMod p) (x : ZMod p → A) :
    (∏ j, t.mulVec (z j) (x j)) =
      (power (ZMod p) t).mulVec (fun y => ∏ j, z j (y j)) x := by
  simp only [Matrix.mulVec, dotProduct, power, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]

set_option maxHeartbeats 800000 in
/-- Evaluation of a tensor of cocycles, including the Koszul sign
of cyclic permutation of homogeneous chains. -/
theorem evaluate (hp : Odd p) (n : ℕ) (e : Γ → C) (deg : Γ → ℕ)
    (tensor : (ZMod p → C) → D)
    (span : Submodule.span (ZMod p) (Set.range fun b : ZMod p → Γ => tensor (e ∘ b)) = ⊤)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (bd : End (ZMod p) C) (d R : End (ZMod p) D)
    (hd : ∀ b : ZMod p → Γ, ∃ ε : ZMod p → ZMod p, d (tensor (e ∘ b)) =
      ∑ j, ε j • tensor (Function.update (e ∘ b) j (bd (e (b j)))))
    (hr : ∀ b : ZMod p → Γ, R (tensor (e ∘ b)) =
      (-1 : ZMod p)^(deg (b (-1)) * ∑ j ∈ Finset.univ.erase (-1), deg (b j)) •
        tensor (e ∘ (rotation p Γ b)))
    (w : C →ₗ[ZMod p] (A → ZMod p)) (hw : ∀ c, w (bd c) = 0)
    (hdeg : ∀ b, deg b ≠ n → w (e b) = 0) (o : A) (u : C →ₗ[ZMod p] ZMod p)
    (ho : ∀ c, w c o = u c) :
    ∃ W : D →ₗ[ZMod p] ((ZMod p → A) → ZMod p),
      (∀ v, W (d v) = 0) ∧ (∀ v x, W (R v) (rotation p A x) = W v x) ∧
      (∀ v, W v (pureRow p o) = read (fun _ => u) v) ∧
      (∀ v ∈ Submodule.span (ZMod p) {v | ∃ b : ZMod p → Γ,
        p*n < ∑ j, deg (b j) ∧ tensor (e ∘ b) = v}, W v = 0) ∧
      ∀ (g : End (ZMod p) D) (f : End (ZMod p) C) (t : Matrix A A (ZMod p)),
        (∀ c, g (tensor c) = tensor (f ∘ c)) →
        (∀ c, w (f c) = t.mulVec (w c)) →
        ∀ v, W (g v) = (power (ZMod p) t).mulVec (W v) := by
  let W : D →ₗ[ZMod p] ((ZMod p → A) → ZMod p) :=
    LinearMap.pi fun x => read fun j => (LinearMap.proj (x j)).comp w
  have hW (c : ZMod p → C) (x : ZMod p → A) :
      W (tensor c) x = ∏ j, w (c j) (x j) := by
    exact hread (fun j => (LinearMap.proj (x j)).comp w) c
  have hWfun (c : ZMod p → C) :
      W (tensor c) = fun x => ∏ j, w (c j) (x j) :=
    funext (hW c)
  have hall (v : D) :
      v ∈ Submodule.span (ZMod p)
        (Set.range fun b : ZMod p → Γ => tensor (e ∘ b)) := by
    rw [span]
    exact Submodule.mem_top
  have hzero (b : ZMod p → Γ) (hb : ¬ ∀ j, deg (b j) = n) :
      W (tensor (e ∘ b)) = 0 := by
    obtain ⟨j, hj⟩ := not_forall.mp hb
    funext x
    rw [hW, Pi.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hdeg _ hj]
  have hrot (b : ZMod p → Γ) (x : ZMod p → A) :
      W (tensor (e ∘ (rotation p Γ b))) (rotation p A x) =
        W (tensor (e ∘ b)) x := by
    rw [hW, hW]
    apply Fintype.prod_equiv (Equiv.subRight (1 : ZMod p))
    intro j
    rfl
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hv := hall v
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, rfl⟩ := hv
      obtain ⟨ε, hε⟩ := hd b
      rw [hε, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul]
      have hz :
          W (tensor (Function.update (e ∘ b) j (bd (e (b j))))) = 0 := by
        funext x
        rw [hW, Pi.zero_apply]
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [hw]
      rw [hz, smul_zero]
    | zero => simp
    | add v v' _ _ ih ih' =>
      simp only [map_add, ih, ih', add_zero]
    | smul a v _ ih =>
      simp only [map_smul, ih, smul_zero]
  · intro v x
    have hv := hall v
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, rfl⟩ := hv
      rw [hr, map_smul, Pi.smul_apply, smul_eq_mul, hrot]
      by_cases hb : ∀ j, deg (b j) = n
      · have hs := rotation_sign hp n (fun j => deg (b j)) hb
        rw [hs, one_mul]
      · rw [hzero b hb, Pi.zero_apply, mul_zero]
    | zero => simp
    | add v v' _ _ ih ih' =>
      simp only [map_add, Pi.add_apply, ih, ih']
    | smul a v _ ih =>
      simp only [map_smul, Pi.smul_apply, ih]
  · intro v
    have hv := hall v
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, rfl⟩ := hv
      rw [hW, hread]
      simp only [pureRow, ho]
    | zero => simp
    | add v v' _ _ ih ih' =>
      simp only [map_add, Pi.add_apply, ih, ih']
    | smul a v _ ih =>
      simp only [map_smul, Pi.smul_apply, ih]
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hlt, rfl⟩ := hv
      apply hzero b
      intro hb
      have heq : (∑ j, deg (b j)) = p * n := by
        simp only [hb, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, Nat.cast_id]
      exact (ne_of_lt hlt) heq.symm
    | zero => simp
    | add v v' _ _ ih ih' =>
      simp only [map_add, ih, ih', add_zero]
    | smul a v _ ih =>
      simp only [map_smul, ih, smul_zero]
  · intro g f t hg hf v
    have hv := hall v
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, rfl⟩ := hv
      rw [hg, hWfun, hWfun]
      funext x
      simp only [Function.comp_apply, hf]
      exact power_mulVec_prod t (fun j => w (e (b j))) x
    | zero => simp
    | add v v' _ _ ih ih' =>
      simp only [map_add, ih, ih', Matrix.mulVec_add]
    | smul a v _ ih =>
      simp only [map_smul, ih, Matrix.mulVec_smul]

end RankCriteria.TensorEvaluation

end
