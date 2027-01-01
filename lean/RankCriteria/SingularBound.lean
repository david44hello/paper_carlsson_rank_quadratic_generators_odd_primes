-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.MovingKernel
public import RankCriteria.KernelSupply
public import RankCriteria.TripleDual

@[expose] public section
noncomputable section

namespace RankCriteria.SingularBound

open Module

variable {k L Q C : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
open MovingKernel

theorem unitDual {v : L} (hv : v ≠ 0) : ∃ f : Dual k L, f v = 1 := by
  have h : ∃ f : Dual k L, f v ≠ 0 := by
    by_contra! h
    apply hv
    apply (Module.evalEquiv k L).injective
    apply LinearMap.ext
    intro φ
    change φ v = φ 0
    rw [h,map_zero]
  obtain ⟨f,hf⟩ := h
  exact ⟨(f v)⁻¹ • f,by simp [hf]⟩

private theorem moving (Z : L →ₗ[k] Q →ₗ[k] C) (q : ℕ)
    (htr : ∀ f : Dual k L, ∃ P : C →ₗ[k] Q,
      (∀ v w : L, ∀ t : Q,
        Z w (P (Z v t)) - Z v (P (Z w t)) = f v • Z w t - f w • Z v t) ∧
      ∀ v, f v = 1 → finrank k (LinearMap.ker (Z v)) ≤ q ∧
        finrank k (Module.End.eigenspace ((Z v).comp P) (-1)) ≤ q)
    (h : moves Z) : finrank k L ≤ q+1 := by
  obtain ⟨v,hv,t,ht,hw⟩ := h
  obtain ⟨f,hf⟩ := unitDual (k := k) hv
  obtain ⟨P,hP,hbound⟩ := htr f
  obtain ⟨hker,heig⟩ := hbound v hf
  by_cases hd : 1 < finrank k (LinearMap.ker (Z.flip t))
  · have hh := KernelSupply.independent Z (fun g => by
      obtain ⟨A,hA,_⟩ := htr g
      exact ⟨A,hA⟩) v hv t ht hw hd
    omega
  have hi : LinearMap.range (Z.flip t) ≤ Module.End.eigenspace ((Z v).comp P) (-1) := by
    rintro _ ⟨w,rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    change Z v (P (Z w t)) = (-1 : k) • Z w t
    simpa [ht,hf] using hP w v t
  have hdim := (Submodule.finrank_mono hi).trans heig
  have hr := (Z.flip t).finrank_range_add_finrank_ker
  omega

/-- Exceptional directions with a uniformly bounded multiplicity
in the triple relation. -/
theorem bound [IsAlgClosed k] (Z : L →ₗ[k] Q →ₗ[k] C) (q : ℕ)
    (hd : finrank k Q = finrank k C)
    (hne : ∀ v, v ≠ 0 → Z v ≠ 0)
    (htr : ∀ f : Dual k L, ∃ P : C →ₗ[k] Q,
      (∀ v w : L, ∀ t : Q,
        Z w (P (Z v t)) - Z v (P (Z w t)) = f v • Z w t - f w • Z v t) ∧
      ∀ v, f v = 1 → ∀ a : k, finrank k (Module.End.eigenspace (P.comp (Z v)) a) ≤ q) :
    finrank k L ≤ q+1 := by
  by_cases hL : 1 < finrank k L
  · rcases MovingKernel.either Z hne hL with h | h
    · refine moving Z q ?_ h
      intro f
      obtain ⟨P,hP,hb⟩ := htr f
      refine ⟨P,hP,fun v hv => ?_⟩
      obtain ⟨hk,_,he,_⟩ := TripleDual.transfer (Z v) P q hd (hb v hv)
      exact ⟨hk,he⟩
    · refine moving (transposed Z) q ?_ h
      intro f
      obtain ⟨P,hP,hb⟩ := htr f
      refine ⟨-P.dualMap,?_,?_⟩
      · intro v w t
        apply LinearMap.ext
        intro x
        change -t (Z v (P (Z w x))) - -t (Z w (P (Z v x))) =
          f v * t (Z w x) - f w * t (Z v x)
        have h' := congrArg t (hP v w x)
        rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h'
        rw [← h']
        abel
      · intro v hv
        obtain ⟨_,hk,_,he⟩ := TripleDual.transfer (Z v) P q hd (hb v hv)
        exact ⟨hk,he⟩
  · omega

end RankCriteria.SingularBound

end
