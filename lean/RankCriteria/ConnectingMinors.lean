-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.TripleMinors
public import RankCriteria.Connecting

@[expose] public section
noncomputable section

namespace RankCriteria.ConnectingMinors

open Module

variable {k E C P S : Type*} [Field k] [AddCommGroup E] [Module k E]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P] [AddCommGroup S] [Module k S]
variable {N T ι : Type*} [AddCommGroup N] [Module k N] [AddCommGroup T] [Module k T]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype ι] [DecidableEq ι]
open RankCriteria.LogAction RankCriteria.Evaluation
variable [IsAlgClosed k] [FiniteDimensional k T]
open MinorEntry MvPolynomial

set_option maxHeartbeats 1200000 in
theorem minors (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
    (hn : ∀ i, ((g i).val - 1) ^ (p-1) = 0)
    (a : E →ₗ[k] C) (b : P →ₗ[k] S) (d : S →ₗ[k] N)
    (U : E →ₗ[k] P →ₗ[k] P) (V : E →ₗ[k] S →ₗ[k] S) (W : C →ₗ[k] P →ₗ[k] S)
    (Z : C →ₗ[k] S →ₗ[k] N) (hU : ∀ x y, b (U x y) = W (a x) y + V x (b y))
    (G : ι → End k E) (J : ι → End k C) (L₀ : ι → End k P) (M : ι → End k S)
    (R : ι → End k N)
    (hm : ∀ i j f, M i (M j f) = M j (M i f))
    (hb : ∀ i v, b (L₀ i v) = M i (b v))
    (hd : ∀ i v, d (M i v) = R i (d v))
    (hV : ∀ i x y, M i (V x y) = V (G i x) (M i y))
    (hW : ∀ i x y, M i (W x y) = W (J i x) (L₀ i y))
    (hZ : ∀ i x y, R i (Z x y) = Z (J i x) (M i y))
    (hdV : ∀ x y, d y = 0 → d (V x y) = Z (a x) y)
    (e : E) (he : ∀ w, V e w = w)
    (f : S) (hf : d f = 0) (hf' : ∀ i, M i f - f ∈ LinearMap.range b)
    (π : S →ₗ[k] End k T) (hπ : ∀ y, π (b y) = 0) (hπf : π f = 1)
    (hπg : ∀ i w, d w = 0 → π (M i w) = (g i).val * π w * (g i).inv)
    (forms : Submodule k ((ι → k) →ₗ[k] (ι → k) →ₗ[k] k))
    (hdata : ∀ η ∈ forms, ∃ z : C, (∀ y, d (W z y) = -Z z (b y)) ∧
      (∀ w, b w = 0 → W z w ∈ LinearMap.range b) ∧ Z z f ∈ LinearMap.range d ∧
      ∃ u : ι → E, (∀ i, a (u i) = J i z - z) ∧
      ∀ i j, G i (u j) - u j - (G j (u i) - u i) =
        η (Pi.single i 1) (Pi.single j 1) • e)
    (u : ι → k) (L : Submodule k (ι → k)) :
    let X := LogSection.sectionMap p g
    X u * X u ≠ 0 → X u ^ (p-1) = 0 →
    Disjoint L (Complement.undetected forms u) →
    L ⊔ (LinearMap.ker (productMap X u) ⊓ Complement.undetected forms u) =
        LinearMap.ker (productMap X u) →
    ∀ F : L →ₗ[k] (T ⧸ LinearMap.range (X u)) →ₗ[k] LinearMap.ker (X u),
      (∀ v : L, ∀ t : T, (F v ((LinearMap.range (X u)).mkQ t)).val = X v t) →
      (∀ φ : Dual k L, ∃ B : LinearMap.ker (X u) →ₗ[k] T ⧸ LinearMap.range (X u), ∀ v w,
        (F w).comp (B.comp (F v)) - (F v).comp (B.comp (F w)) = φ v • F w - φ w • F v) ∧
      (let A := fun i => LinearMap.toMatrix
          (Module.finBasis k (T ⧸ LinearMap.range (X u))) (Module.finBasis k (LinearMap.ker (X u)))
          (F (Module.finBasis k L i))
       (∀ r : ℕ, 0 < r → r < p → (∃ y, r ≤ (pencil A y).rank) →
          MinorSpan.minors A r = homogeneousSubmodule _ k r) ∧
        ∀ y, (pencil A y).rank < p → ∀ v, v ≠ 0 → (pencil A y).rank ≤ (pencil A v).rank) ∧
      ((∃ v, Function.Bijective (F v)) →
        let m := finrank k (T ⧸ LinearMap.range (X u))
        p ^ (finrank k L - 1) ≤ m^2 ∧ (2 ≤ finrank k L → p ∣ m)) := by
  intro X hs hx hdis hcover
  obtain ⟨hd',hl,hr⟩ := Complement.support X forms u L hdis hcover
  have hcomm : ∀ v w, Commute (X v) (X w) :=
    LogSum.commute p g (fun i j => LogIdentity.commute p _ _ (hc i j))
  intro F hF
  have mixed : ∀ η ∈ forms, ∃ Y : (ι → k) → End k T, ∀ v w,
      X v * Y w - Y w * X v - (X w * Y v - Y v * X w) = η v w • (1 : End k T) := by
    intro η hη
    obtain ⟨z,hdW,hprev,htop,v,hv,hdef⟩ := hdata η hη
    obtain ⟨Y,hY⟩ := ((Connecting.section_mixed p g hc a b d U V W Z hU G J L₀ M R hm hb hd hV hW hZ hdV e he f hf hf' π hπ hπf hπg
      η z hdW hprev htop v hv hdef).2 hn).2
    exact ⟨Y,hY⟩
  have hh := Dilation.exceptional p X forms hcomm mixed u hs L.subtype hd' hl
  have eq (v : L) : TripleBridge.induced (X u) (X.comp L.subtype) hl
      (fun w => (hcomm (L.subtype w) u).eq.trans (hl w)) v = F v := by
    ext t
    exact (hF v t).symm
  dsimp only at hh
  have hfunc : TripleBridge.induced (X u) (X.comp L.subtype) hl
      (fun w => (hcomm (L.subtype w) u).eq.trans (hl w)) = F := LinearMap.ext (fun v => eq v)
  rw [hfunc] at hh
  refine ⟨hh.1,TripleMinors.criterion p F hh.1 (Module.finBasis k L)
    (Module.finBasis k _) (Module.finBasis k _),?_⟩
  intro hi m
  have hdiv : p ^ (finrank k L - 1) ∣ m := hh.2 hi
  have hpos : 0 < m := by
    by_contra! hzero
    have hq := (LinearMap.range (X u)).finrank_quotient_add_finrank
    have he : LinearMap.range (X u) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change m + _ = _ at hq
      omega
    have hit := LinearMap.range_eq_top.mp he
    have hpow : ∀ j : ℕ, Function.Surjective (X u ^ j) := by
      intro j
      induction j with
      | zero => exact fun t => ⟨t,by simp⟩
      | succ j ih =>
        rw [pow_succ]
        exact ih.comp hit
    have h := hpow (p-1)
    rw [hx] at h
    apply hs
    apply LinearMap.ext
    intro t
    obtain ⟨a,ha⟩ := h t
    rw [← ha]
    simp
  refine ⟨(Nat.le_of_dvd hpos hdiv).trans (by nlinarith),?_⟩
  intro hL
  exact dvd_trans (dvd_pow_self _ (by omega : finrank k L - 1 ≠ 0)) hdiv

end RankCriteria.ConnectingMinors

end
