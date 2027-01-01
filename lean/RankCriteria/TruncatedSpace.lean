-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.CyclicAction

@[expose] public section
noncomputable section

namespace RankCriteria.TruncatedSpace

open Module

open CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [FiniteDimensional k V]

private theorem finrank_map_add_ker (F : V →ₗ[k] W) (U : Submodule k V) :
    finrank k (U.map F) + finrank k ↥(U ⊓ LinearMap.ker F) = finrank k U := by
  let G := F.comp U.subtype
  have hr : LinearMap.range G = U.map F := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  let T : LinearMap.ker G →ₗ[k] V :=
    U.subtype.comp (LinearMap.ker G).subtype
  have ht : Function.Injective T := by
    intro a b hab
    exact Subtype.ext (Subtype.ext hab)
  have hT : LinearMap.range T = U ⊓ LinearMap.ker F := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val.property, a.property⟩
    · rintro ⟨hv, hF⟩
      exact ⟨⟨⟨v, hv⟩, hF⟩, rfl⟩
  have hd := (LinearEquiv.ofInjective T ht).finrank_eq
  rw [hT] at hd
  rw [← hr, ← hd]
  exact G.finrank_range_add_finrank_ker

private theorem finrank_ker_map_le [FiniteDimensional k W]
    (F : V →ₗ[k] W) (A : End k V) (B : End k W)
    (U : Submodule k V) (hU : U.map A ≤ U)
    (hc : ∀ v : V, F (A v) = B (F v)) :
    finrank k ↥(U.map F ⊓ LinearMap.ker B) ≤
      finrank k ↥(U ⊓ LinearMap.ker A) := by
  have hmap : (U.map A).map F = (U.map F).map B := by
    ext w
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨F v, ⟨v, hv, rfl⟩, (hc v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨A v, ⟨v, hv, rfl⟩, hc v⟩
  have hincl : U.map A ⊓ LinearMap.ker F ≤ U ⊓ LinearMap.ker F :=
    inf_le_inf hU le_rfl
  have hd := Submodule.finrank_mono hincl
  have h₁ := finrank_map_add_ker A U
  have h₂ := finrank_map_add_ker B (U.map F)
  have h₃ := finrank_map_add_ker F U
  have h₄ := finrank_map_add_ker F (U.map A)
  rw [hmap] at h₄
  omega

private theorem idempotent_survives (b a : R) (hb : IsNilpotent b)
    (ha : a * a = a) (hne : ∃ z : V, a • z ≠ 0) :
    ∃ z : V, ¬ ∃ w : V, b • w = a • z := by
  by_contra! h
  have hp (n : ℕ) (v : V) : ∃ w : V, b ^ n • (a • w) = a • v := by
    induction n generalizing v with
    | zero =>
      exact ⟨v, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := h v
      obtain ⟨w, hw⟩ := ih u
      refine ⟨w, ?_⟩
      rw [pow_succ', mul_smul, hw, smul_comm b a u, hu, ← mul_smul, ha]
  obtain ⟨n, hn⟩ := hb
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw⟩ := hp n v
  apply hv
  rw [← hw, hn, zero_smul]

theorem quotient (x : R) (q : ℕ) (hq : 0 < q) (hx : IsNilpotent x)
    (e : ι → R) (he : ∀ i, e i * e i = e i) (hne : ∀ i, ∃ z : V, e i • z ≠ 0) :
    let S := LinearMap.range (Algebra.lsmul k R V (x^q))
    let M := V ⧸ S
    (∀ z : M, x^q • z = 0) ∧ (∀ i, ∃ z : M, e i • z ≠ 0) ∧
    finrank k (LinearMap.ker (action k (V := M) x)) ≤
      finrank k (LinearMap.ker (action k (V := V) x)) ∧
    ∀ i, finrank k ↥(LinearMap.range (action k (V := M) (e i)) ⊓ LinearMap.ker (action k x)) ≤
      finrank k ↥(LinearMap.range (action k (V := V) (e i)) ⊓ LinearMap.ker (action k x)) := by
  intro S M
  let π : V →ₗ[k] M := S.mkQ.restrictScalars k
  have hπ : Function.Surjective π := S.mkQ_surjective
  letI : FiniteDimensional k M := Module.Finite.of_surjective π hπ
  have hsmul (a : R) (v : V) : π (a • v) = a • π v := by
    exact map_smul S.mkQ a v
  have hzero (v : V) : π v = 0 ↔ v ∈ S := by
    change S.mkQ v = 0 ↔ v ∈ S
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hcomm (a : R) (v : V) :
      π (action k a v) = action k a (π v) := hsmul a v
  have hxq : IsNilpotent (x ^ q) := by
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    rw [← pow_mul, Nat.mul_comm q n, pow_mul, hn, zero_pow hq.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨v, rfl⟩ := hπ z
    rw [← hsmul, hzero]
    exact ⟨v, rfl⟩
  · intro i
    obtain ⟨v, hv⟩ := idempotent_survives (x ^ q) (e i) hxq (he i) (hne i)
    refine ⟨π v, ?_⟩
    intro hz
    rw [← hsmul] at hz
    exact hv ((hzero _).mp hz)
  · have htop : (⊤ : Submodule k V).map π = ⊤ := by
      apply top_unique
      intro w _
      obtain ⟨v, rfl⟩ := hπ w
      exact ⟨v, by simp, rfl⟩
    have h := finrank_ker_map_le π (action k x) (action k x)
      ⊤ le_top (hcomm x)
    have hleft : (⊤ : Submodule k M) ⊓ LinearMap.ker (action k (V := M) x) =
        LinearMap.ker (action k (V := M) x) :=
      le_antisymm inf_le_right (le_inf le_top le_rfl)
    have hright : (⊤ : Submodule k V) ⊓ LinearMap.ker (action k (V := V) x) =
        LinearMap.ker (action k (V := V) x) :=
      le_antisymm inf_le_right (le_inf le_top le_rfl)
    rw [htop, hleft, hright] at h
    exact h
  · intro i
    let U := LinearMap.range (action k (V := V) (e i))
    have hstable : U.map (action k x) ≤ U := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨x • z, smul_comm (e i) x z⟩
    have himage : U.map π = LinearMap.range (action k (V := M) (e i)) := by
      ext w
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨π z, (hcomm (e i) z).symm⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨v, rfl⟩ := hπ z
        exact ⟨action k (e i) v, ⟨v, rfl⟩, hcomm (e i) v⟩
    have h := finrank_ker_map_le π (action k x) (action k x)
      U hstable (hcomm x)
    rw [himage] at h
    exact h

end RankCriteria.TruncatedSpace

end
