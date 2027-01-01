-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MixedCochain
public import RankCriteria.LogDirections

@[expose] public section
noncomputable section

namespace RankCriteria.Connecting

open Module

variable {k E C P S : Type*} [Field k] [AddCommGroup E] [Module k E]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P] [AddCommGroup S] [Module k S]
variable {N T ι : Type*} [AddCommGroup N] [Module k N] [AddCommGroup T] [Module k T]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype ι] [DecidableEq ι]
open RankCriteria.LogAction RankCriteria.Evaluation

/-- From the low-degree primitives and the vanishing products
to the mixed coordinates on a top summand and its log section. -/
theorem section_mixed (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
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
    (η : (ι → k) →ₗ[k] (ι → k) →ₗ[k] k)
    (z : C) (hdW : ∀ y, d (W z y) = -Z z (b y))
    (hprev : ∀ w, b w = 0 → W z w ∈ LinearMap.range b)
    (htop : Z z f ∈ LinearMap.range d)
    (u : ι → E) (hu : ∀ i, a (u i) = J i z - z)
    (hη : ∀ i j, G i (u j) - u j - (G j (u i) - u i) = η (Pi.single i 1) (Pi.single j 1) • e) :
    (∃ H : ι → End k T, ∀ i j, diff (g i) (H j) - diff (g j) (H i) =
      η (Pi.single i 1) (Pi.single j 1) • (1 : End k T)) ∧
    ((∀ i, ((g i).val - 1) ^ (p-1) = 0) →
    let X := LogSection.sectionMap p g
    (∀ x y, Commute (X x) (X y)) ∧ ∃ Y : (ι → k) →ₗ[k] End k T, ∀ x y,
      X x * Y y - Y y * X x - (X y * Y x - Y x * X y) = η x y • (1 : End k T)) := by
  obtain ⟨H,hH⟩ := MixedCochain.mixed g a b d U V W Z hU G J L₀ M R hm hb hd hV hW hZ hdV e he f hf hf' π hπ hπf hπg
    (fun i j => η (Pi.single i 1) (Pi.single j 1)) z hdW hprev htop u hu hη
  exact ⟨⟨H,hH⟩,fun hn => LogSection.section_mixed p g hc hn η H hH⟩

variable [IsAlgClosed k] [FiniteDimensional k T]

/-- Use the connecting cochains to supply the mixed equations
for all forms and deduce divisibility at an invertible member. -/
theorem divisibility (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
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
    X u * X u ≠ 0 → Disjoint L (Complement.undetected forms u) →
    L ⊔ (LinearMap.ker (productMap X u) ⊓ Complement.undetected forms u) =
        LinearMap.ker (productMap X u) →
    ∀ Z' : L →ₗ[k] (T ⧸ LinearMap.range (X u)) →ₗ[k] LinearMap.ker (X u),
      (∀ v : L, ∀ t : T, (Z' v ((LinearMap.range (X u)).mkQ t)).val = X v t) →
      (∃ v, Function.Bijective (Z' v)) →
      p ^ (finrank k ↥(componentsAt X u ⊔ forms.map (evalForms u)) -
        finrank k (componentsAt X u) - 1) ∣ finrank k (T ⧸ LinearMap.range (X u)) := by
  refine LogDirections.divisibility p g hc hn forms ?_ u L
  intro η hη
  obtain ⟨z,hdW,hprev,htop,v,hv,hdef⟩ := hdata η hη
  exact (section_mixed p g hc a b d U V W Z hU G J L₀ M R hm hb hd hV hW hZ hdV e he f hf hf' π hπ hπf hπg
    η z hdW hprev htop v hv hdef).1

end RankCriteria.Connecting

end
