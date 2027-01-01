-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.SharpData
public import RankCriteria.MaxRank

@[expose] public section
noncomputable section

namespace RankCriteria.SharpPencil

open Module

open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]

private theorem independent_option_of_notMem
    {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] (p : Submodule k V)
    (b : ι → p) (hb : LinearIndependent k b)
    (f : V) (hf : f ∉ p) :
    LinearIndependent k
      (fun i : Option ι => i.elim f (fun j => (b j : V))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let y : p := ∑ i, c (some i) • b i
  have hrel : c none • f + p.subtype y = 0 := by
    rw [Fintype.sum_option] at hc
    change c none • f + p.subtype (∑ i, c (some i) • b i) = 0
    rw [map_sum]
    simp only [map_smul]
    first
    | exact hc
    | rw [add_comm]
      exact hc
  have hm : c none • f ∈ p := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    exact p.neg_mem y.property
  have hn : c none = 0 := by
    by_contra hne
    apply hf
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
      p.smul_mem (c none)⁻¹ hm
  have hy : y = 0 := by
    rw [hn, zero_smul, zero_add] at hrel
    exact Subtype.ext hrel
  intro i
  cases i with
  | none => exact hn
  | some j =>
    exact (Fintype.linearIndependent_iff.mp hb) (fun i => c (some i)) hy j

private theorem exists_fin_basis
    (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] :
    Nonempty (Module.Basis (Fin (finrank K W)) K W) := by
  letI : Module.Free K W :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace K W)
  exact ⟨Module.finBasis K W⟩

private theorem card_le_of_mem
    {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] (p : Submodule k V)
    [FiniteDimensional k p]
    (v : ι → V) (hv : LinearIndependent k v)
    (hp : ∀ i, v i ∈ p) :
    Fintype.card ι ≤ finrank k p := by
  classical
  let v' : ι → p := fun i => ⟨v i, hp i⟩
  have hind : LinearIndependent k v' := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    refine (Fintype.linearIndependent_iff.mp hv) c ?_ i
    have he := congrArg p.subtype hc
    rw [map_sum, map_zero] at he
    simp only [map_smul] at he
    exact he
  exact hind.fintype_card_le_finrank

set_option maxHeartbeats 800000 in
private theorem mem_of_pencil_aux [Infinite k]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (p : Submodule k V) (q : k → Submodule k V)
    (hmax : ∀ t, finrank k (q t) ≤ finrank k p)
    (hlift : ∀ x : p, ∃ y : V, ∀ t : k, (x : V) + t • y ∈ q t)
    (f : V) (hf : ∀ t : k, t ≠ 0 → f ∈ q t) :
    f ∈ p := by
  classical
  by_contra hnot
  let n := finrank k p
  obtain ⟨b⟩ := exists_fin_basis k p
  choose d hd using hlift
  let v : Option (Fin n) → V :=
    fun i => i.elim f (fun j => (b j : V))
  let z : Option (Fin n) → V :=
    fun i => i.elim 0 (fun j => d (b j))
  have hv : LinearIndependent k v :=
    independent_option_of_notMem p b b.linearIndependent f hnot
  have hbad := MaxRank.finite_dependent_pencil v z hv
  obtain ⟨t, ht⟩ := (hbad.insert 0).exists_notMem
  have ht0 : t ≠ 0 := fun he => ht (Or.inl he)
  have htind : LinearIndependent k (fun i => v i + t • z i) := by
    by_contra hdep
    exact ht (Or.inr hdep)
  have hp : ∀ i, v i + t • z i ∈ q t := by
    intro i
    cases i with
    | none =>
      change f + t • (0 : V) ∈ q t
      rw [smul_zero, add_zero]
      exact hf t ht0
    | some j =>
      change (b j : V) + t • d (b j) ∈ q t
      exact hd (b j) t
  have hle : Fintype.card (Option (Fin n)) ≤ n :=
    (card_le_of_mem (q t) (fun i => v i + t • z i) htind hp).trans (hmax t)
  rw [Fintype.card_option, Fintype.card_fin] at hle
  omega

set_option maxHeartbeats 800000 in
private theorem mem_values_of_pencil [Infinite k]
    (S : Submodule k (D →ₗ[k] Dual k D))
    (u : D) (hmax : ∀ v, finrank k (values S v) ≤ finrank k (values S u))
    (w : D) (f : Dual k D)
    (hf : ∀ t : k, t ≠ 0 → f ∈ values S (u + t • w)) :
    f ∈ values S u := by
  refine mem_of_pencil_aux (values S u)
    (fun t : k => values S (u + t • w))
    (fun t => hmax (u + t • w)) ?_ f hf
  intro x
  have hx : ∃ Q ∈ S, Q u = (x : Dual k D) := x.property
  obtain ⟨Q, hQ, he⟩ := hx
  refine ⟨Q w, ?_⟩
  intro t
  refine ⟨Q, hQ, ?_⟩
  change Q (u + t • w) = (x : Dual k D) + t • Q w
  rw [map_add, map_smul, he]

theorem twice [Infinite k] (S A : Submodule k (D →ₗ[k] Dual k D))
    (ha : ∀ v, values A v ≤ values S v)
    (u : D) (hmax : ∀ v, finrank k (values S v) ≤ finrank k (values S u))
    (B : D →ₗ[k] Dual k D) (hb : B ∈ S ⊔ A) (hu : B u = 0) :
    ∀ w, B w ∈ values S u ∧ ∀ Q ∈ S, Q u = B w → Q w ∈ values S u := by
  have hB : ∀ x, B x ∈ values S x := by
    intro x
    obtain ⟨C, hC, E, hE, rfl⟩ := Submodule.mem_sup.mp hb
    rw [LinearMap.add_apply]
    have hCx : C x ∈ values S x := ⟨C, hC, rfl⟩
    have hEx : E x ∈ values A x := ⟨E, hE, rfl⟩
    exact (values S x).add_mem hCx (ha x hEx)
  intro w
  have hw : ∀ t : k, t ≠ 0 → B w ∈ values S (u + t • w) := by
    intro t ht
    have h := (values S (u + t • w)).smul_mem t⁻¹ (hB (u + t • w))
    rw [map_add B, map_smul B, hu, zero_add, smul_smul,
      inv_mul_cancel₀ ht, one_smul] at h
    exact h
  refine ⟨mem_values_of_pencil S u hmax w (B w) hw, ?_⟩
  intro Q hQ he
  apply mem_values_of_pencil S u hmax w (Q w)
  intro t ht
  have hQx : Q (u + t • w) ∈ values S (u + t • w) := ⟨Q, hQ, rfl⟩
  have h := (values S (u + t • w)).sub_mem hQx (hw t ht)
  rw [map_add Q, map_smul Q, he, add_sub_cancel_left] at h
  simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using
    (values S (u + t • w)).smul_mem t⁻¹ h

end RankCriteria.SharpPencil

end
