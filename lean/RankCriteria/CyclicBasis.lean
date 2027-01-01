-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.GeneratorTest
public import RankCriteria.CyclicPreparation
public import RankCriteria.LiftCut

@[expose] public section
noncomputable section

namespace RankCriteria.CyclicBasis

open Module

open WordLevel Grouped CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [Infinite k] [Fintype ι] [FiniteDimensional k V] [FiniteDimensional k R]
    [FiniteDimensional k L]
open Finset NormIncidence IncidenceWord

private theorem positive (x b : R) (q : ℕ) (hx : ∀ z : V, x^q • z = 0)
    (hb : ∃ z : V, b • z ≠ 0) :
    0 < finrank k ↥(LinearMap.range (action k (V := V) b) ⊓ LinearMap.ker (action k x)) := by
  classical
  obtain ⟨z,hz⟩ := hb
  have hex : ∃ n : ℕ, x^n • b • z = 0 := ⟨q,hx _⟩
  let n := Nat.find hex
  have hn : x^n • b • z = 0 := Nat.find_spec hex
  have hp : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero,one_smul] at hn
    exact hz hn
  let t := x^(n-1) • b • z
  have ht : t ≠ 0 := Nat.find_min hex (show n-1 < n by omega)
  let S := LinearMap.range (action k (V := V) b) ⊓ LinearMap.ker (action k x)
  have hm : t ∈ S := by
    refine ⟨⟨x^(n-1) • z,smul_comm b (x^(n-1)) z⟩,?_⟩
    change x • x^(n-1) • b • z = 0
    rw [← mul_smul,← pow_succ',Nat.sub_add_cancel hp]
    exact hn
  exact Module.finrank_pos_iff.mpr ⟨⟨(⟨t,hm⟩ : S),0,fun h => ht (congrArg Subtype.val h)⟩⟩

set_option maxHeartbeats 2200000 in
theorem obstruction (x : R) (B : L →ₗ[k] R)
    (hR : ∀ z : R, ∃ n, z ∈ level x B n)
    (U : Submodule k V)
    (hgen : ∀ S : Submodule k V, U ≤ S → (∀ a : R, ∀ z ∈ S, a • z ∈ S) → S = ⊤)
    (e : ι → R) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (h1 : ∑ i, e i = 1) (hne : ∀ i, ∃ z : V, e i • z ≠ 0)
    (ε : ι → R →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (hi : Function.Injective (fun i => (ε i).toLinearMap.comp B)) (v : L) (hv : B v = 1)
    (q : ℕ) (hx : ∀ z : V, x^q • z = 0)
    (ψ : V →ₗ[k] W) (hu : ∀ z ∈ U, ψ z = 0)
    (hk : ∀ z, ψ z = 0 → ψ (x • z) = 0)
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0) (hq : 0 < q)
    (P : ℕ) [CharP k (P+1)] (hp : 0 < P)
    (d : ℕ) (hdim : finrank k (LinearMap.ker (action k (V := V) x)) ≤ d)
    (hd : d ≤ 5*q) (hlarge : 560*(q : ℝ)*Real.sqrt q < (P:ℝ)+1) :
    let D := 2*⌈Real.sqrt d⌉₊+2
    ∃ H : ℕ → Submodule k L, Monotone H ∧
      (∀ l : List L, l.length = D*q → (∀ y ∈ l, y ∈ H 0) →
        ∀ z : V, (l.map B).prod • z = 0) ∧
      (∀ j, ∀ l : List L, l.length = D*q → (∀ y ∈ l, y ∈ H (j+1)) →
        ∀ z : V, ψ (x^(2^j+2^j) • (l.map B).prod • z) = 0) ∧
      ∃ v : Basis (Fin (finrank k L)) k L,
        (∀ j ≤ Nat.log 2 q + 1, (outside (H j) v).card = finrank k L - finrank k (H j)) ∧
        ∀ s : ℕ, ∀ t : Fin (finrank k L) → Fin P → Finset (Fin s),
          (∀ b c, (t b c).Nonempty) →
          (∀ i, degree t i ≤ P+q) →
          (∀ i, P+1 ≤ degree t i → (∑ a ∈ (outside (H 0) v)ᶜ, linear t i a) ≤ D*q) →
          (∀ j ∈ range (Nat.log 2 q + 1), ∀ i, P+(2*2^j+2) ≤ degree t i →
            (∑ a ∈ (outside (H (j+1)) v)ᶜ, linear t i a) ≤ D*q) →
          finrank k L ≤ s := by
  classical
  intro D₀
  let w := fun i => finrank k ↥(LinearMap.range (action k (V := V) (e i)) ⊓ LinearMap.ker (action k x))
  obtain ⟨u,h⟩ := CyclicPreparation.prepare x B hR U hgen e he ho h1 hne ε hn hi v hv q hx ψ hu hk hy
  let I : Ideal R := CyclicOrbit.annihilator u
  let T := R ⧸ I
  let φ := Ideal.Quotient.mkₐ k I
  let X := φ x
  let D := φ.toLinearMap.comp B
  let J := Ideal.span ({X} : Set T)
  let C := T ⧸ J
  let π := Ideal.Quotient.mkₐ k J
  obtain ⟨χ,f,hg,hp',hk',he',ho',h1',hn',ht,hv',hx',hc,hw,hwidth,hker,hf,hact⟩ := h
  have hχ : (fun i => ((χ i).comp π).toLinearMap.comp D) = fun i => (ε i).toLinearMap.comp B :=
    funext ht
  have hi' : Function.Injective (fun i => ((χ i).comp π).toLinearMap.comp D) := hχ.symm ▸ hi
  let bin := fun i => Nat.log 2 (w i)+1
  have hb (i) : 2^(bin i) ≤ 2*w i := by
    have hi : 0 < w i := positive x (e i) q hx (hne i)
    rw [show bin i = Nat.log 2 (w i)+1 by rfl, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hi.ne')
  have hsize (i) : w i ≤ 2^(bin i) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  let N := Nat.log 2 q + 1 + univ.sup bin
  have hN : Nat.log 2 q < N := by unfold N; omega
  have hbin (i) : bin i < N := by
    have h := Finset.le_sup (f := bin) (mem_univ i)
    unfold N; omega
  obtain ⟨hM,A,hcomm,hnil,hcut⟩ := LiftCut.nil x B e ε h1 hn q hx
  obtain ⟨H,hmono,hpair,b,hb',htest⟩ := GeneratorTest.conclusion X D π hg hp' hk' (fun i => φ (e i)) he' ho' h1' χ hn' hi'
    v hv' d q hq hx' (hc.trans hdim) w (hw.trans hdim) hwidth f hker hf
    bin hb hsize N hN hbin P hp hd (hM.le.trans hdim) A hcomm hnil hlarge
  refine ⟨H,hmono,?_,?_,b,fun j hj => hb' j (by omega),htest⟩
  · intro l hl hu'
    have hkill := hcut _ D₀ (hpair 0).2 l hl hu'
    refine LiftCut.vanish B e ε ho h1 l hkill (LinearMap.id : V →ₗ[k] V) ?_
    intro i _ y hy'
    have hβ := (hpair 0).1 y (hu' _ hy') _ (Submodule.subset_span
      ⟨i,show i ∈ Grouped.active (fun t => φ (e t)) f X 0 from mem_univ i,rfl⟩)
    exact (DFunLike.congr_fun (ht i).symm y).trans hβ
  · intro j l hl hu'
    have hkill := hcut _ D₀ (hpair (j+1)).2 l hl hu'
    refine LiftCut.vanish B e ε ho h1 l hkill (ψ.comp (action k (x^(2^j+2^j)))) ?_
    intro i hi' y hy'
    have hβ := (hpair (j+1)).1 y (hu' _ hy') _ (Submodule.subset_span
      ⟨i,(hact i j).mpr hi',rfl⟩)
    exact (DFunLike.congr_fun (ht i).symm y).trans hβ

end RankCriteria.CyclicBasis

end
