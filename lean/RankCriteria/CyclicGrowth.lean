-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.GeneratorTest

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicGrowth

open Module

open Finset ActiveRanks WordLevel Grouped
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]
variable [Infinite k] {M L : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    {C : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C]

/-- One sequence of filtration increments simultaneously bounds all
independent active selections at separated dyadic scales. -/
theorem increments (x : T) (B : L →ₗ[k] T) (π : T →ₐ[k] C)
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
    (hf : ∀ i, level x B (2^i) ≤ LinearMap.ker (shift f x i)) :
    ∃ G : ℕ → ℕ, (∀ N, ∑ i ∈ range N, G i ≤ d*q) ∧
      ∀ i j r : ℕ, j+3 ≤ i → ∀ l : Fin r → ι,
        LinearIndependent k (fun b => ((ε (l b)).comp π).toLinearMap.comp B) →
        (∀ b, l b ∈ active e f x (i+1)) → (∀ b, w (l b) ≤ 2^j) →
        r * (2^i)^2 ≤ 8 * 2^j * G i := by
  classical
  obtain ⟨hm,_,_,hs,hmul⟩ := filtered x B
  let D := fun a => finrank k (level x B a)
  have hD : Monotone D := fun _ _ h => Submodule.finrank_mono (hm h)
  have hT := QuotientLength.length x d q hx hcoker
  refine ⟨fun i => D (2^i) - D (2^i/2), fun N =>
    ScaleJump.total N d q D hD (fun i => (Submodule.finrank_le _).trans hT), ?_⟩
  intro i j r hij l hl ha hsmall
  have hjs : 0 < (2:ℕ)^j := by positivity
  have hdim' (b : Fin r) :
      finrank k (LinearMap.range (Algebra.lmul k C (π (e (l b))))) ≤ 2^j :=
    (hwidth _).trans (hsmall b)
  have hproj := LocalProjection.project x B π hgen ⟨q,hx⟩ hk e he ho ε hn _ hjs l hl hdim'
  obtain ⟨g,u,z,hg,hz,hu⟩ := LocalSeparation.separate x B π hpπ hk e he ho h1 ε hn hi v hv
    _ hjs l hl hdim'
  have hli : Function.Injective l := fun b c h =>
    hl.injective (congrArg (fun z => ((ε z).comp π).toLinearMap.comp B) h)
  have hactive (b : Fin r) : 2^i+1 ≤ finrank k
      (LinearMap.range ((shift f x i).comp (Algebra.lmul k T (e (l b))))) := by
    apply ImageString.length (shift f x i) x (e (l b)) ⟨q,hx⟩ (Grouped.kernel f x hker i)
    have hb := ha b
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at hb
    obtain ⟨t,ht⟩ := hb
    refine ⟨t,?_⟩
    change f (x^(2^i)*(x^(2^i)*(e (l b)*t))) ≠ 0
    rwa [← mul_assoc,← pow_add]
  have hh := Separated.bound _ hm hmul x ⟨q,hx⟩ hs i j hij (fun b => e (l b))
    (fun b => he _) (fun b c h => ho _ _ (fun h' => h (hli h'))) hproj g u z hg hz hu
    _ (hf i) hactive
  rw [Fintype.card_fin] at hh
  exact hh

end RankCriteria.CyclicGrowth

end
