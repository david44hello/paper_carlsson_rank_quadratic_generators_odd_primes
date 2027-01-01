-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.LocalProjection
public import RankCriteria.LocalSeparation
public import RankCriteria.NormIncidence

@[expose] public section
noncomputable section

namespace RankCriteria.GeneratorTest

open Module

open Finset ActiveRanks WordLevel Grouped NormIncidence IncidenceWord
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]
variable [Infinite k] {M L : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    {C : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C]

theorem conclusion (x : T) (B : L →ₗ[k] T) (π : T →ₐ[k] C)
    (hgen : Submodule.span k (Set.range fun l : List L => (l.map (π.toLinearMap.comp B)).prod) = ⊤)
    (hpπ : Function.Surjective π) (hk : ∀ y : T, π y = 0 → ∃ z, y = x*z)
    (e : ι → T) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0) (h1 : ∑ i, e i = 1)
    (ε : ι → C →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (π (e i) * t))
    (hi : Function.Injective (fun i => ((ε i).comp π).toLinearMap.comp B))
    (v : L) (hv : ∀ i, ε i (π (B v)) = 1)
    (d q : ℕ) (hq : 0 < q) (hx : x^q = 0)
    (hcoker : finrank k (T ⧸ LinearMap.range (Algebra.lmul k T x)) ≤ d)
    (w : ι → ℕ) (hw : ∑ b, w b ≤ d)
    (hwidth : ∀ b, finrank k (LinearMap.range (Algebra.lmul k C (π (e b)))) ≤ w b)
    (f : T →ₗ[k] W) (hker : ∀ u, f u = 0 → f (x*u) = 0)
    (hf : ∀ i, level x B (2^i) ≤ LinearMap.ker (shift f x i))
    (bin : ι → ℕ) (hb : ∀ b, 2^(bin b) ≤ 2*w b) (hsize : ∀ b, w b ≤ 2^(bin b))
    (N : ℕ) (hN : Nat.log 2 q < N) (hbin : ∀ b, bin b < N)
    (P : ℕ) [CharP k (P+1)] (hp : 0 < P) (hd : d ≤ 5*q)
    (hdim : finrank k M ≤ d) (C₀ : L →ₗ[k] End k M)
    (hcomm : ∀ u v, Commute (C₀ u) (C₀ v)) (hnil : ∀ u, IsNilpotent (C₀ u))
    (hlarge : 560*(q : ℝ)*Real.sqrt q < (P:ℝ)+1) :
    let χ := fun i => ((ε i).comp π).toLinearMap.comp B
    let D := 2*⌈Real.sqrt d⌉₊+2
    ∃ H : ℕ → Submodule k L, Monotone H ∧
      (∀ j, (∀ u ∈ H j, ∀ β ∈ space χ (active e f x j), β u = 0) ∧
        ∀ l : List L, l.length = D → (∀ u ∈ l, u ∈ H j) → (l.map C₀).prod = 0) ∧
      ∃ v : Basis (Fin (finrank k L)) k L,
        (∀ j ≤ N, (outside (H j) v).card = finrank k L - finrank k (H j)) ∧
        ∀ s : ℕ, ∀ t : Fin (finrank k L) → Fin P → Finset (Fin s),
          (∀ b c, (t b c).Nonempty) →
          (∀ i, degree t i ≤ P+q) →
          (∀ i, P+1 ≤ degree t i → (∑ a ∈ (outside (H 0) v)ᶜ, linear t i a) ≤ D*q) →
          (∀ j ∈ range (Nat.log 2 q + 1), ∀ i, P+(2*2^j+2) ≤ degree t i →
            (∑ a ∈ (outside (H (j+1)) v)ᶜ, linear t i a) ≤ D*q) →
          finrank k L ≤ s := by
  have h := WordLevel.filtered x B
  refine NormIncidence.obstruction (level x B) h.1 h.2.2.2.2 x h.2.2.2.1 d q hq hx
    hcoker w bin hw hb (fun i => ((ε i).comp π).toLinearMap.comp B)
    e he ho f hker hf ?_ N hN hbin P hp hd hdim C₀ hcomm hnil hlarge
  intro j r _ l hl hbin'
  have hs : 0 < (2:ℕ)^j := by positivity
  have hdim' (b : Fin r) :
      finrank k (LinearMap.range (Algebra.lmul k C (π (e (l b))))) ≤ 2^j := by
    rw [← hbin' b]
    exact (hwidth _).trans (hsize _)
  have hproj := LocalProjection.project x B π hgen ⟨q,hx⟩ hk e he ho ε hn _ hs l hl hdim'
  obtain ⟨g,u,z,hg,hz,hu⟩ := LocalSeparation.separate x B π hpπ hk e he ho h1 ε hn hi v hv
    _ hs l hl hdim'
  exact ⟨g,u,z,hproj,hg,hz,hu⟩

end RankCriteria.GeneratorTest

end
