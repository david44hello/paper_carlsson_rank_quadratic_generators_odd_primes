-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Grouped
public import RankCriteria.AdaptFlag
public import RankCriteria.IncidenceWord

@[expose] public section
noncomputable section

namespace RankCriteria.NormIncidence

open Module

open Finset ActiveRanks
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]
variable [Infinite k] {M L : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
open Grouped IncidenceWord

/-- A single adapted basis rules out every surviving assignment with
fewer slots than variables. -/
theorem obstruction (F : ℕ → Submodule k T) (hm : Monotone F)
    (hmul : ∀ i j, ∀ u ∈ F i, ∀ v ∈ F j, u*v ∈ F (i+j))
    (x : T) (hs : ∀ i, ∀ v ∈ F i, x*v ∈ F i)
    (d q : ℕ) (hq : 0 < q) (hx : x^q = 0)
    (hcoker : finrank k (T ⧸ LinearMap.range (Algebra.lmul k T x)) ≤ d)
    (w bin : ι → ℕ) (hw : ∑ b, w b ≤ d) (hb : ∀ b, 2^(bin b) ≤ 2*w b)
    (χ : ι → Dual k L) (e : ι → T) (he : ∀ b, e b * e b = e b)
    (ho : ∀ b c, b ≠ c → e b * e c = 0)
    (f : T →ₗ[k] W) (hker : ∀ u, f u = 0 → f (x*u) = 0)
    (hf : ∀ i, F (2^i) ≤ LinearMap.ker (shift f x i))
    (hsep : ∀ j r : ℕ, 0 < r → ∀ l : Fin r → ι,
      LinearIndependent k (fun b => χ (l b)) → (∀ b, bin (l b) = j) →
      ∃ g u z : T,
        (∀ t : T, ∃ v ∈ F (2*2^j), ∀ b, e (l b) * v = e (l b) * t) ∧
        g ∈ F (2*2^j) ∧ (∀ b, e (l b) * g = e (l b) * (x*z)) ∧
        ∃ v, (1 - ∑ b, e (l b)) * (u*g - 1) = x*v)
    (N : ℕ) (hN : Nat.log 2 q < N) (hbin : ∀ b, bin b < N)
    (P : ℕ) [CharP k (P+1)] (hp : 0 < P) (hd : d ≤ 5*q)
    (hdim : finrank k M ≤ d) (B : L →ₗ[k] End k M)
    (hcomm : ∀ u v, Commute (B u) (B v)) (hn : ∀ u, IsNilpotent (B u))
    (hlarge : 560*(q : ℝ)*Real.sqrt q < (P:ℝ)+1) :
    let D := 2*⌈Real.sqrt d⌉₊+2
    ∃ H : ℕ → Submodule k L, Monotone H ∧
      (∀ j, (∀ u ∈ H j, ∀ β ∈ space χ (active e f x j), β u = 0) ∧
        ∀ l : List L, l.length = D → (∀ u ∈ l, u ∈ H j) → (l.map B).prod = 0) ∧
      ∃ v : Basis (Fin (finrank k L)) k L,
        (∀ j ≤ N, (outside (H j) v).card = finrank k L - finrank k (H j)) ∧
        ∀ s : ℕ, ∀ t : Fin (finrank k L) → Fin P → Finset (Fin s),
          (∀ b c, (t b c).Nonempty) →
          (∀ i, degree t i ≤ P+q) →
          (∀ i, P+1 ≤ degree t i → (∑ a ∈ (outside (H 0) v)ᶜ, linear t i a) ≤ D*q) →
          (∀ j ∈ range (Nat.log 2 q + 1), ∀ i, P+(2*2^j+2) ≤ degree t i →
            (∑ a ∈ (outside (H (j+1)) v)ᶜ, linear t i a) ≤ D*q) →
          finrank k L ≤ s := by
  classical
  intro D
  obtain ⟨H,hmono,hcut,hobs⟩ := Grouped.obstruction F hm hmul x hs d q hq hx hcoker w bin hw hb
    χ e he ho f hker hf hsep N hN hbin P hp hd hdim B hcomm hn hlarge
  obtain ⟨v,hv⟩ := AdaptFlag.adapted H hmono N
  refine ⟨H,hmono,hcut,v,hv,?_⟩
  intro s t ht hdegree h0 hj
  obtain ⟨hcol,hrow,a,htotal,hn⟩ := IncidenceWord.term t ht
  let U := fun j => if j ≤ N then outside (H j) v else ∅
  refine hobs s (finrank k L) a (degree t) (linear t) U hcol hrow hdegree htotal hn ?_ ?_ ?_
  · intro j
    unfold U
    split
    · next h => exact (hv j h).le
    · simp
  · simpa [U] using h0
  · intro j hl
    have h : j+1 ≤ N := by have := Finset.mem_range.mp hl; omega
    simpa [U,h] using hj j hl

end RankCriteria.NormIncidence

end
