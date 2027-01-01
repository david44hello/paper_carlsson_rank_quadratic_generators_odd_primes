-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MixedCross
public import RankCriteria.MixedClosed
public import RankCriteria.LogAction

@[expose] public section
noncomputable section

namespace RankCriteria.MixedCochain

open Module

variable {k E C P S : Type*} [Field k] [AddCommGroup E] [Module k E]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P] [AddCommGroup S] [Module k S]
variable {N T ι : Type*} [AddCommGroup N] [Module k N] [AddCommGroup T] [Module k T]

open LogAction

/-- The scalar alternating defect of the degree-zero primitives
acts by a mixed coboundary on every indicated top summand. -/
theorem mixed (g : ι → (End k T)ˣ) (a : E →ₗ[k] C) (b : P →ₗ[k] S) (d : S →ₗ[k] N)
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
    (η : ι → ι → k) (z : C) (hdW : ∀ y, d (W z y) = -Z z (b y))
    (hprev : ∀ w, b w = 0 → W z w ∈ LinearMap.range b)
    (htop : Z z f ∈ LinearMap.range d)
    (u : ι → E) (hu : ∀ i, a (u i) = J i z - z)
    (hη : ∀ i j, G i (u j) - u j - (G j (u i) - u i) = η i j • e) :
    ∃ H : ι → End k T, ∀ i j, diff (g i) (H j) - diff (g j) (H i) =
      η i j • (1 : End k T) := by
  choose q hq using fun i => LinearMap.mem_range.mp (hf' i)
  obtain ⟨l,hl⟩ := htop
  let K := fun i => V (u i) (M i f) - W z (q i) - (M i l - l)
  have hk (i) : d (K i) = 0 :=
    MixedClosed.closed a b d V W Z (J i) (M i) (R i) (hd i) (hZ i)
      z f l (u i) (q i) hf hl hdV hdW (hu i) (hq i)
  refine ⟨fun i => π (K i),?_⟩
  intro i j
  let w := L₀ i (q j) - q j - (L₀ j (q i) - q i)
  obtain ⟨hw,hex⟩ := MixedCross.compare a b U V W hU G J L₀ M hm hb hV hW z f l u q hu hq i j
  obtain ⟨t,ht⟩ := hprev w hw
  have ht' : W z w = b t := ht.symm
  have hmf : π (M i (M j f)) = 1 := by
    have h (r) : π (M r f) = 1 := by
      rw [hπg r _ hf,hπf,mul_one,(g r).val_inv]
    rw [hπg i _ (by rw [hd,hf,map_zero]),h j,mul_one,(g i).val_inv]
  unfold diff
  rw [← hπg i _ (hk j),← hπg j _ (hk i),← map_sub,← map_sub,← map_sub]
  change π (M i (K j) - K j - (M j (K i) - K i)) = _
  change M i (K j) - K j - (M j (K i) - K i) =
    V (G i (u j) - u j - (G j (u i) - u i)) (M i (M j f)) - W z w -
      b (U (u i) (L₀ i (q j)) - U (u j) (L₀ j (q i))) at hex
  rw [hex,hη,ht',map_smul,LinearMap.smul_apply,he,map_sub,map_sub,hπ,hπ,
    sub_zero,sub_zero,map_smul,hmf]

end RankCriteria.MixedCochain

end
