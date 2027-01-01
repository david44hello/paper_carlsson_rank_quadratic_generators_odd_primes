-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.BinarySeparator
public import RankCriteria.FilteredQuad
public import RankCriteria.LocalIndex
public import RankCriteria.LocalRemainder
public import RankCriteria.ScalePower

@[expose] public section
noncomputable section

namespace RankCriteria.LocalSeparation

open Module

open WordLevel
variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]
variable {C ι : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C] [Fintype ι]
variable [FiniteDimensional k L]
variable {β : Type*} [Fintype β]
variable [Infinite k]

theorem separate (x : T) (B : L →ₗ[k] T) (π : T →ₐ[k] C)
    (hp : Function.Surjective π) (hk : ∀ y : T, π y = 0 → ∃ z, y = x*z)
    (e : ι → T) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0) (h1 : ∑ i, e i = 1)
    (ε : ι → C →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (π (e i) * t))
    (hi : Function.Injective (fun i => ((ε i).comp π).toLinearMap.comp B))
    (v : L) (hv : ∀ i, ε i (π (B v)) = 1)
    (s : ℕ) (hs : 0 < s) (l : β → ι)
    (hli : LinearIndependent k (fun b => ((ε (l b)).comp π).toLinearMap.comp B))
    (hd : ∀ b, finrank k (LinearMap.range (Algebra.lmul k C (π (e (l b))))) ≤ s) :
    ∃ g u z : T, g ∈ level x B (2*s) ∧ (∀ b, e (l b) * g = e (l b) * (x*z)) ∧
      ∃ w, (1 - ∑ b, e (l b)) * (u*g - 1) = x*w := by
  classical
  let U := Finset.univ.image l
  have hl : Function.Injective l := fun i j h =>
    hli.injective (congrArg (fun c => ((ε c).comp π).toLinearMap.comp B) h)
  have hu : ∀ j ∉ U, ∃ y ∈ level x B 2, (∀ i ∈ U, ε i (π y) = 0) ∧ ε j (π y) ≠ 0 := by
    intro j hj
    obtain ⟨y,hmem,hy,hnz⟩ := BinarySeparator.binary B x
      (fun b => (ε (l b)).comp π) ((ε j).comp π) hli v (fun _ => hv _) (hv j)
      (fun b heq => hj (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hi heq⟩))
    refine ⟨y,hmem,?_,hnz⟩
    intro i hi'
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hi'
    exact hy b
  obtain ⟨y,hy,hzero,hout⟩ := FilteredQuad.choose (fun i => (ε i).comp π) U _ hu
  have he' (i : ι) : π (e i) * π (e i) = π (e i) := by rw [← map_mul,he]
  have hsel (b : β) : π (e (l b) * y^s) = 0 := by
    rw [map_mul,map_pow]
    exact LocalIndex.vanish k C _ _ (he' _) (hn _ _
      (hzero _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))) s hs (hd b)
  let D := ∑ b, e (l b)
  have hD : π (D*y^s) = 0 := by
    simp [D,Finset.sum_mul,map_sum,hsel]
  obtain ⟨z,hz⟩ := hk _ hD
  have hleft (b : β) : e (l b) * D = e (l b) := by
    unfold D
    rw [Finset.mul_sum, Finset.sum_eq_single b,he]
    · intro c _ h
      exact ho _ _ (fun h' => h (hl h'.symm))
    · simp
  have inv (i : ι) (hi' : i ∉ Set.range l) : ε i (π (y^s)) ≠ 0 := by
    rw [map_pow,map_pow]
    exact pow_ne_zero _ (hout i (by simpa [U] using hi'))
  obtain ⟨u,hu⟩ := LocalRemainder.invert (fun i => π (e i)) he'
    (fun i j hij => by rw [← map_mul,ho i j hij,map_zero]) ε hn
    (by rw [← map_sum,h1,map_one]) l hl _ inv
  obtain ⟨t,rfl⟩ := hp u
  refine ⟨y^s,t,z,ScalePower.power x B 2 s y hy,?_,hk _ ?_⟩
  · intro b
    rw [← hz,← mul_assoc,hleft]
  · simp only [map_mul,map_sub,map_one,map_sum]
    exact hu

end RankCriteria.LocalSeparation

end
