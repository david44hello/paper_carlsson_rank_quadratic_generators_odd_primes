-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicEstimate
public import RankCriteria.CyclicBasis
public import RankCriteria.TruncatedSpace

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicModule

open Module

open WordLevel Grouped CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [Infinite k] [Fintype ι] [FiniteDimensional k V] [FiniteDimensional k R]
    [FiniteDimensional k L]
open Finset NormIncidence IncidenceWord

set_option maxHeartbeats 2000000 in
theorem increments (x : R) (B : L →ₗ[k] R)
    (hR : ∀ z : R, ∃ n, z ∈ level x B n)
    (U : Submodule k V)
    (hgen : ∀ S : Submodule k V, U ≤ S → (∀ a : R, ∀ z ∈ S, a • z ∈ S) → S = ⊤)
    (e : ι → R) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (h1 : ∑ i, e i = 1) (hne : ∀ i, ∃ z : V, e i • z ≠ 0)
    (ε : ι → R →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (hi : Function.Injective (fun i => (ε i).toLinearMap.comp B)) (v : L) (hv : B v = 1)
    (q : ℕ) (hq : 0 < q) (hxn : IsNilpotent x)
    (ψ : V →ₗ[k] W) (hψ : ∀ z : V, ψ (x^q • z) = 0)
    (hu : ∀ z ∈ U, ψ z = 0)
    (hk : ∀ z, ψ z = 0 → ψ (x • z) = 0)
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0) :
    let d := finrank k (LinearMap.ker (action k (V := V) x))
    let w := fun i => finrank k ↥(LinearMap.range (action k (V := V) (e i)) ⊓ LinearMap.ker (action k x))
    ∃ G : ℕ → ℕ, (∀ N, ∑ i ∈ range N, G i ≤ d*q) ∧
      ∀ i j r : ℕ, j+3 ≤ i → ∀ l : Fin r → ι,
        LinearIndependent k (fun b => (ε (l b)).toLinearMap.comp B) →
        (∀ b, ∃ z : V, ψ (x^(2^i+2^i) • e (l b) • z) ≠ 0) → (∀ b, w (l b) ≤ 2^j) →
        r * (2^i)^2 ≤ 8 * 2^j * G i := by
  intro d w
  let S := LinearMap.range (Algebra.lsmul k R V (x^q))
  let M := V ⧸ S
  let π := (S.mkQ.restrictScalars k)
  have hpπ : Function.Surjective π := Submodule.mkQ_surjective S
  have hπ (r : R) (z : V) : π (r • z) = r • π z := map_smul S.mkQ _ _
  have hS : S.restrictScalars k ≤ LinearMap.ker ψ := by
    rintro _ ⟨v,rfl⟩
    exact hψ v
  let ψ₀ : M →ₗ[k] W := (S.restrictScalars k).liftQ ψ hS
  have hv₀ (z : V) : ψ₀ (π z) = ψ z := rfl
  let F := ψ₀
  have hF (z : V) : F (π z) = ψ z := hv₀ z
  have hk' (z : M) (hz : F z = 0) : F (x • z) = 0 := by
    obtain ⟨a,rfl⟩ := hpπ z
    rw [← hπ,hF]
    exact hk _ hz
  have hy' (y : L) (z : M) (hz : F z = 0) : F ((x*B y) • z) = 0 := by
    obtain ⟨a,rfl⟩ := hpπ z
    rw [← hπ,hF]
    rw [hF] at hz
    exact hy y _ hz
  have hu' : ∀ z ∈ U.map π, F z = 0 := by
    rintro _ ⟨a,ha,rfl⟩
    rw [hF]
    exact hu a ha
  have hgen' : ∀ N : Submodule k M, U.map π ≤ N → (∀ a : R, ∀ z ∈ N, a • z ∈ N) → N = ⊤ := by
    intro N hN hs
    have h : N.comap π = ⊤ := by
      refine hgen _ (Submodule.map_le_iff_le_comap.mp hN) ?_
      intro a z hz
      rw [Submodule.mem_comap,hπ]
      exact hs _ _ hz
    apply top_unique
    intro z _
    obtain ⟨a,rfl⟩ := hpπ z
    exact (show a ∈ N.comap π by rw [h]; trivial)
  obtain ⟨hx,hne',hd',hw'⟩ := TruncatedSpace.quotient (k := k) x q hq hxn e he hne
  obtain ⟨G,hG,hbound⟩ := CyclicEstimate.increments x B hR (U.map π) hgen' e he ho h1 hne' ε hn
    hi v hv q hx F hu' hk' hy' hq
  refine ⟨G,fun N => (hG N).trans (Nat.mul_le_mul_right q hd'),?_⟩
  intro i j r hij l hl ha hsmall
  apply hbound i j r hij l hl _ (fun b => (hw' _).trans (hsmall b))
  intro b
  obtain ⟨z,hz⟩ := ha b
  refine ⟨π z,?_⟩
  change F _ ≠ 0
  rw [← hπ,← hπ,hF]
  exact hz

set_option maxHeartbeats 2000000 in
theorem basis (x : R) (B : L →ₗ[k] R)
    (hR : ∀ z : R, ∃ n, z ∈ level x B n)
    (U : Submodule k V)
    (hgen : ∀ S : Submodule k V, U ≤ S → (∀ a : R, ∀ z ∈ S, a • z ∈ S) → S = ⊤)
    (e : ι → R) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (h1 : ∑ i, e i = 1) (hne : ∀ i, ∃ z : V, e i • z ≠ 0)
    (ε : ι → R →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (hi : Function.Injective (fun i => (ε i).toLinearMap.comp B)) (v : L) (hv : B v = 1)
    (q : ℕ) (hq : 0 < q) (hxn : IsNilpotent x)
    (ψ : V →ₗ[k] W) (hψ : ∀ z : V, ψ (x^q • z) = 0)
    (hu : ∀ z ∈ U, ψ (x • z) = 0)
    (hk : ∀ z, ψ z = 0 → ψ (x • z) = 0)
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0)
    (P : ℕ) [CharP k (P+1)] (hp : 0 < P)
    (d : ℕ) (hdim : finrank k (LinearMap.ker (action k (V := V) x)) ≤ d)
    (hd : d ≤ 5*q) (hlarge : 560*(q : ℝ)*Real.sqrt q < (P:ℝ)+1) :
    let D := 2*⌈Real.sqrt d⌉₊+2
    ∃ H : ℕ → Submodule k L, Monotone H ∧
      (∀ l : List L, l.length = D*q → (∀ y ∈ l, y ∈ H 0) →
        ∀ z : V, ψ ((l.map B).prod • z) = 0) ∧
      (∀ j, ∀ l : List L, l.length = D*q → (∀ y ∈ l, y ∈ H (j+1)) →
        ∀ z : V, ψ (x • x^(2^j+2^j) • (l.map B).prod • z) = 0) ∧
      ∃ v : Basis (Fin (finrank k L)) k L,
        (∀ j ≤ Nat.log 2 q + 1, (outside (H j) v).card = finrank k L - finrank k (H j)) ∧
        ∀ s : ℕ, ∀ t : Fin (finrank k L) → Fin P → Finset (Fin s),
          (∀ b c, (t b c).Nonempty) →
          (∀ i, degree t i ≤ P+q) →
          (∀ i, P+1 ≤ degree t i → (∑ a ∈ (outside (H 0) v)ᶜ, linear t i a) ≤ D*q) →
          (∀ j ∈ range (Nat.log 2 q + 1), ∀ i, P+(2*2^j+2) ≤ degree t i →
            (∑ a ∈ (outside (H (j+1)) v)ᶜ, linear t i a) ≤ D*q) →
          finrank k L ≤ s := by
  intro D
  let S := LinearMap.range (Algebra.lsmul k R V (x^q))
  let M := V ⧸ S
  let π := (S.mkQ.restrictScalars k)
  have hpπ : Function.Surjective π := Submodule.mkQ_surjective S
  have hπ (r : R) (z : V) : π (r • z) = r • π z := map_smul S.mkQ _ _
  have hS : S.restrictScalars k ≤ LinearMap.ker ψ := by
    rintro _ ⟨v,rfl⟩
    exact hψ v
  let ψ₀ : M →ₗ[k] W := (S.restrictScalars k).liftQ ψ hS
  have hv₀ (z : V) : ψ₀ (π z) = ψ z := rfl
  let F := ψ₀.comp (action k (V := M) x)
  have hF (z : V) : F (π z) = ψ (x • z) := by
    change ψ₀ (x • π z) = _
    rw [← hπ,hv₀]
  have hker (z : M) (hz : ψ₀ z = 0) : ψ₀ (x • z) = 0 := by
    obtain ⟨a,rfl⟩ := hpπ z
    rw [← hπ,hv₀]
    exact hk a hz
  have hk' (z : M) (hz : F z = 0) : F (x • z) = 0 := hker _ hz
  have hy' (y : L) (z : M) (hz : F z = 0) : F ((x*B y) • z) = 0 := by
    obtain ⟨a,rfl⟩ := hpπ z
    rw [← hπ,hF,smul_comm x (x*B y)]
    rw [hF] at hz
    exact hy y _ hz
  have hu' : ∀ z ∈ U.map π, F z = 0 := by
    rintro _ ⟨a,ha,rfl⟩
    rw [hF]
    exact hu a ha
  have hgen' : ∀ N : Submodule k M, U.map π ≤ N → (∀ a : R, ∀ z ∈ N, a • z ∈ N) → N = ⊤ := by
    intro N hN hs
    have h : N.comap π = ⊤ := by
      refine hgen _ (Submodule.map_le_iff_le_comap.mp hN) ?_
      intro a z hz
      rw [Submodule.mem_comap,hπ]
      exact hs _ _ hz
    apply top_unique
    intro z _
    obtain ⟨a,rfl⟩ := hpπ z
    exact (show a ∈ N.comap π by rw [h]; trivial)
  obtain ⟨hx,hne',hd',hw'⟩ := TruncatedSpace.quotient (k := k) x q hq hxn e he hne
  obtain ⟨H,hmono,hzero,hcut,hbasis⟩ := CyclicBasis.obstruction x B hR (U.map π) hgen' e he ho
    h1 hne' ε hn hi v hv q hx F hu' hk' hy' hq P hp d (hd'.trans hdim) hd hlarge
  refine ⟨H,hmono,?_,?_,hbasis⟩
  · intro l hl hmem z
    rw [← hv₀,hπ,hzero l hl hmem,map_zero]
  · intro j l hl hmem z
    rw [← hF,hπ,hπ]
    exact hcut j l hl hmem (π z)

end RankCriteria.CyclicModule

end
