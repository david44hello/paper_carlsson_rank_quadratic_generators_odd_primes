-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.PowerCup
public import RankCriteria.ClassStructure
public import RankCriteria.CupPresentation
public import RankCriteria.LetterPower

@[expose] public section
noncomputable section

namespace RankCriteria.CupApplications

open Module

open MultiBox OrbitOperators SlotMaps DiagonalChange
variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {R C D : Type*} [AddCommGroup D] [Module (ZMod p) D] [CommRing R] [Algebra (ZMod p) R] [CharP R p]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open ScalarClasses CochainClass FiniteTests ClassStructure CupData Weight CupTable
variable {k V : Type*} [Field k] [Algebra (ZMod p) k] [Ring V] [Algebra k V] [CharP V p]
    {I : Type*} [Fintype I]
variable {A U : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup U] [Module k U] {m n : ℕ}

set_option maxHeartbeats 1800000 in
theorem dimension (hp : Odd p)
    (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (e : Basis ((ι → ZMod p) × Ω) (ZMod p) C)
    (hfree : ∀ i x, back (p := p) C J y i (e x) = e (x.1 - Pi.single i 1, x.2))
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (deg : ((ι → ZMod p) × Ω) → ℕ)
    (tensor : (ZMod p → C) → D)
    (span : Submodule.span (ZMod p) (Set.range fun b : ZMod p → ((ι → ZMod p) × Ω) => tensor (e ∘ b)) = ⊤)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (bd : End R C) (hbd : ∀ c, bd (bd c) = 0) (d σ : End (ZMod p) D)
    (hd : ∀ b : ZMod p → ((ι → ZMod p) × Ω), ∃ ε : ZMod p → ZMod p, d (tensor (e ∘ b)) =
      ∑ j, ε j • tensor (Function.update (e ∘ b) j (bd (e (b j)))))
    (hr : ∀ b : ZMod p → ((ι → ZMod p) × Ω), σ (tensor (e ∘ b)) =
      (-1 : ZMod p)^(deg (b (-1)) * ∑ j ∈ Finset.univ.erase (-1), deg (b j)) •
        tensor (e ∘ (rotation p ((ι → ZMod p) × Ω) b)))
    (g : ι → End (ZMod p) D)
    (hg : ∀ i c, g i (tensor c) = tensor (back (p := p) C J y i ∘ c))
    (Δ : ℕ → C →ₗ[ZMod p] D)
    (hgrade : ∀ j x, Δ j (e x) ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → ((ι → ZMod p) × Ω), (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v})
    (hΔ : ∀ j i c, Δ j (back (p := p) C J y i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p σ j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (z : I → C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (hq : ∀ B : C →ₗ[ZMod p] k, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (hcup : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R →
      q (embed k u) ^ p = q (embed k ((read (fun _ => u)).comp (Δ 0))))
    (hcentral : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R → ∀ v : V, Commute (q (embed k u)) v)
    (inc : A →ₐ[k] V)
    (B : (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k))
    (hB : ∀ f g i c, B f g ((1 + (y i).val) • c) =
      B (f.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p)))
        (g.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p))) c)
    (hprodB : ∀ f g, (∀ c, f (bd c) = 0) → (∀ c, g (bd c) = 0) →
      (∀ c, B f g (bd c) = 0) ∧ q (B f g) = q f * q g)
    (v : Monomial m n → A) (hv : v (∅, 0) = 1)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → v x * v y = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 →
      v x * v y = ((-1 : k)^crossings x.1 y.1) • v (joinWord x y))
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (P : ℕ) (hPp : P+1 = p) (a : Fin n → ℕ) (ha : ∀ i, a i ∈ Finset.Icc 1 P)
    (hsmall : ∀ i, a i < P → v (pureEven m i (a i + 1)) = 0)
    (hunit : (1 : A) ∈ level J bd q inc 0)
    (ho : ∀ i, v ({i}, 0) ∈ level J bd q inc P)
    (he : ∀ i, ∃ d, Even d ∧ inc (v (pureEven m i 1)) ∈
      (fixed (p := p) k J bd (u P (a i)) e deg d).map q)
    (W : Submodule k A)
    (hl : W ⊓ level J bd q inc (u P P) ≤ Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)))
    (hew : ∀ i, v (pureEven m i (P+1)) ∈ W)
    (T : A →ₗ[k] U) (Q : (C → k) →ₗ[k] U)
    (htr : ∀ x (w : C →ₗ[ZMod p] k), (∀ c, w (bd c) = 0) → q w = inc x →
      T x = Q (fun c => w ((∏ i, ∑ j ∈ Finset.range p, (1 + (y i).val)^j) • c))) :
    let F := level J bd q inc
    F ⌊(P : ℝ) * Real.logb 2 (finrank k A : ℝ)⌋₊ = ⊤ ∧
    (T ≠ 0 → 2^(Fintype.card ι) ≤ finrank k A) ∧
    ∃ D : Finset (Monomial m n),
      D.card = finrank k A ∧
      Submodule.span k (v '' (D : Set (Monomial m n))) = ⊤ ∧
      LinearIndependent k (fun x : ↥D => v x.val) ∧
      ∀ x ∈ D, divisors x ⊆ D ∧ (∀ i, x.2 i ≤ a i) ∧
        v x ∈ F (cost P a x) ∧ cost P a x ≤ ⌊(P : ℝ) * Real.logb 2 (finrank k A : ℝ)⌋₊ := by
  let F := level J bd q inc
  have hP : 0 < P := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨hF,hmul⟩ := ClassStructure.laws J y hy bd q inc B hB hprodB
  have he' (i) : v (pureEven m i 1) ∈ F (u P (a i)) := by
    obtain ⟨d,_,w,hw,hwc⟩ := he i
    exact ⟨w,hw.1,hwc⟩
  have hpow (i) (hai : a i = P) : v (pureEven m i (P+1)) ∈ F (u P P) := by
    obtain ⟨degree,hd',hw⟩ := he i
    rw [hai] at hw
    change inc (v _) ∈ (cycles (p := p) k J bd (u P P)).map q
    rw [LetterPower.expansion v hv hprod,map_pow,hPp]
    have hs : u P P ≤ p-1 := (LetterPower.allowance P hP).trans (by omega)
    exact PowerCup.preserve hp (u P P) hs J y hn e hfree hy deg tensor span read hread bd hbd
      d σ hd hr g hg Δ hgrade hΔ hc hz z hh q hq hcup hcentral _ hd' _ hw
  have hlow : ∀ j < Fintype.card ι * P, F j ≤ LinearMap.ker T := by
    have h := ClassStructure.transfer J y bd q inc T Q htr
    rwa [show p-1 = P by omega] at h
  have hodd : Odd (P+1) := hPp.symm ▸ hp
  let μ : Monomial m n → End k A := fun x => Algebra.lmul k A (v x)
  have hμ : ∀ x y : Monomial m n, Disjoint x.1 y.1 → ∃ c : k, c ≠ 0 ∧
      μ x (v y) = c • v (joinWord x y) :=
    fun x y h => ⟨_,pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero),hprod _ _ h⟩
  have hm : ∀ (x y : Monomial m n) (b d : ℕ), v x ∈ F b → v y ∈ F d → μ x (v y) ∈ F (b+d) :=
    fun x y b d hx hy => hmul b d _ hx _ hy
  have hbase : v (∅,0) ∈ F 0 := hv.symm ▸ hunit
  have H := CupLaw.filtration v μ hzero hμ hgen P hP a ha hsmall F hF hbase ho he' hm W hl hew hpow
  exact ⟨H.1,fun ht => (CupLaw.detected v μ hzero hμ hgen P hP a ha hsmall F hF hbase ho he'
    hm W hl hew hpow (Fintype.card ι) hodd T ht hlow).1,H.2⟩

set_option maxHeartbeats 1800000 in
theorem equality (hp : Odd p)
    (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (e : Basis ((ι → ZMod p) × Ω) (ZMod p) C)
    (hfree : ∀ i x, back (p := p) C J y i (e x) = e (x.1 - Pi.single i 1, x.2))
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (deg : ((ι → ZMod p) × Ω) → ℕ)
    (tensor : (ZMod p → C) → D)
    (span : Submodule.span (ZMod p) (Set.range fun b : ZMod p → ((ι → ZMod p) × Ω) => tensor (e ∘ b)) = ⊤)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (bd : End R C) (hbd : ∀ c, bd (bd c) = 0) (d σ : End (ZMod p) D)
    (hd : ∀ b : ZMod p → ((ι → ZMod p) × Ω), ∃ ε : ZMod p → ZMod p, d (tensor (e ∘ b)) =
      ∑ j, ε j • tensor (Function.update (e ∘ b) j (bd (e (b j)))))
    (hr : ∀ b : ZMod p → ((ι → ZMod p) × Ω), σ (tensor (e ∘ b)) =
      (-1 : ZMod p)^(deg (b (-1)) * ∑ j ∈ Finset.univ.erase (-1), deg (b j)) •
        tensor (e ∘ (rotation p ((ι → ZMod p) × Ω) b)))
    (g : ι → End (ZMod p) D)
    (hg : ∀ i c, g i (tensor c) = tensor (back (p := p) C J y i ∘ c))
    (Δ : ℕ → C →ₗ[ZMod p] D)
    (hgrade : ∀ j x, Δ j (e x) ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → ((ι → ZMod p) × Ω), (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v})
    (hΔ : ∀ j i c, Δ j (back (p := p) C J y i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p σ j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (z : I → C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (hq : ∀ B : C →ₗ[ZMod p] k, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (hcup : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R →
      q (embed k u) ^ p = q (embed k ((read (fun _ => u)).comp (Δ 0))))
    (hcentral : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R → ∀ v : V, Commute (q (embed k u)) v)
    (inc : A →ₐ[k] V)
    (B : (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k))
    (hB : ∀ f g i c, B f g ((1 + (y i).val) • c) =
      B (f.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p)))
        (g.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p))) c)
    (hprodB : ∀ f g, (∀ c, f (bd c) = 0) → (∀ c, g (bd c) = 0) →
      (∀ c, B f g (bd c) = 0) ∧ q (B f g) = q f * q g)
    (v : Monomial m n → A) (hv : v (∅, 0) = 1)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → v x * v y = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 →
      v x * v y = ((-1 : k)^crossings x.1 y.1) • v (joinWord x y))
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (P : ℕ) (hPp : P+1 = p) (a : Fin n → ℕ) (ha : ∀ i, a i ∈ Finset.Icc 1 P)
    (hsmall : ∀ i, a i < P → v (pureEven m i (a i + 1)) = 0)
    (hunit : (1 : A) ∈ level J bd q inc 0)
    (ho : ∀ i, v ({i}, 0) ∈ level J bd q inc P)
    (he : ∀ i, ∃ d, Even d ∧ inc (v (pureEven m i 1)) ∈
      (fixed (p := p) k J bd (u P (a i)) e deg d).map q)
    (W : Submodule k A)
    (hl : W ⊓ level J bd q inc (u P P) ≤ Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)))
    (hew : ∀ i, v (pureEven m i (P+1)) ∈ W)
    (T : A →ₗ[k] U) (Q : (C → k) →ₗ[k] U)
    (htr : ∀ x (w : C →ₗ[ZMod p] k), (∀ c, w (bd c) = 0) → q w = inc x →
      T x = Q (fun c => w ((∏ i, ∑ j ∈ Finset.range p, (1 + (y i).val)^j) • c))) (ht : T ≠ 0) :
    let h := Fintype.card ι
    let F := level J bd q inc
    2^h ≤ finrank k A ∧
    (finrank k A = 2^h →
      ∃ x : Monomial m n, T (v x) ≠ 0 ∧ cost P a x = h * P ∧
        Submodule.span k (v '' (divisors x : Set (Monomial m n))) = ⊤ ∧
        LinearIndependent k (fun z : ↥(divisors x) => v z.val) ∧
        (∀ i, 0 < x.2 i → v (pureEven m i (x.2 i+1)) = 0) ∧
        (∀ y ∈ divisors x, ∀ z ∈ divisors x,
          v y * v z = if Disjoint y.1 z.1 ∧ joinWord y z ∈ divisors x
            then ((-1 : k)^crossings y.1 z.1) • v (joinWord y z) else 0) ∧
        (∀ j, F j = Submodule.span k (v '' {z | z ∈ divisors x ∧ cost P a z ≤ j})) ∧
        ((∀ i, a i = P) → x.2 = 0 ∧ x.1.card = h ∧
          F (P-1) ≤ Submodule.span k ({1} : Set A) ∧
          ∀ (σ : A →ₐ[k] A) (O : Submodule k A), Disjoint O (Submodule.span k ({1} : Set A)) →
            (∀ i, σ (v ({i},0)) - v ({i},0) ∈ O) →
            (∀ z ∈ F P, σ z - z ∈ F (P-1)) →
            ∀ z, σ z = z) ∧
        ∃ t : Fin n → ℕ, x.1.card + ∑ i, t i = h ∧
          (∀ i, x.2 i + 1 = 2 ^ t i) ∧
          (∀ i, 0 < x.2 i →
            0 < t i ∧ a i = x.2 i ∧ 2 ^ t i < P + 1 ∧
            x.2 i * u P (a i) = P * t i ∧ (2 ^ t i - 1) ∣ P * t i)) := by
  let F := level J bd q inc
  have hP : 0 < P := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨hF,hmul⟩ := ClassStructure.laws J y hy bd q inc B hB hprodB
  have he' (i) : v (pureEven m i 1) ∈ F (u P (a i)) := by
    obtain ⟨d,_,w,hw,hwc⟩ := he i
    exact ⟨w,hw.1,hwc⟩
  have hpow (i) (hai : a i = P) : v (pureEven m i (P+1)) ∈ F (u P P) := by
    obtain ⟨degree,hd',hw⟩ := he i
    rw [hai] at hw
    change inc (v _) ∈ (cycles (p := p) k J bd (u P P)).map q
    rw [LetterPower.expansion v hv hprod,map_pow,hPp]
    have hs : u P P ≤ p-1 := (LetterPower.allowance P hP).trans (by omega)
    exact PowerCup.preserve hp (u P P) hs J y hn e hfree hy deg tensor span read hread bd hbd
      d σ hd hr g hg Δ hgrade hΔ hc hz z hh q hq hcup hcentral _ hd' _ hw
  have hlow : ∀ j < Fintype.card ι * P, F j ≤ LinearMap.ker T := by
    have h := ClassStructure.transfer J y bd q inc T Q htr
    rwa [show p-1 = P by omega] at h
  have hodd : Odd (P+1) := hPp.symm ▸ hp
  exact CupPresentation.equality_case v hv hzero hprod hgen P hP a ha hsmall F hF hunit ho
    he' (fun _ b d hx w hw => hmul b d _ hx w hw) W hl hew hpow (Fintype.card ι) hodd T ht hlow

end RankCriteria.CupApplications

end
