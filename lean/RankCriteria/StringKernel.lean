-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Joint
public import RankCriteria.BlockSplit
public import RankCriteria.StringPencil
public import RankCriteria.StringIndependent

@[expose] public section
noncomputable section

namespace RankCriteria.StringKernel

open Module

open Joint
variable {k T L : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L] [Infinite k]

theorem radical (X : L →ₗ[k] End k T) (hc : ∀ u v, Commute (X u) (X v))
    (A : Submodule k (L →ₗ[k] L →ₗ[k] k)) (R : Submodule k L)
    (hR : ∀ v, v ∈ R ↔ ∀ η ∈ A, ∀ u, η v u = 0)
    (p m : ℕ) (hp : ¬ p ∣ m+1) (hmax : ∀ u, X u ^ (m+1) = 0)
    (hsum : ∀ v u, (∃ η ∈ A, η v u ≠ 0) → ∀ P Q : Submodule k T, IsCompl P Q →
      P ≤ P.comap (X v) → Q ≤ Q.comap (X v) → P ≤ P.comap (X u) → Q ≤ Q.comap (X u) →
      p ∣ finrank k P)
    (t : T) (φ : Dual k T) (h : ∃ w, φ ((X w ^ m) t) ≠ 0) :
    LinearMap.ker ((ends t φ).comp X) ≤ R := by
  obtain ⟨w,hw⟩ := h
  intro v hv
  have ht : X v t = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hv)
  have hφ : φ.comp (X v) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hv)
  have test (u : L) (hu : φ ((X u ^ m) t) ≠ 0) (η) (hη : η ∈ A) : η v u = 0 := by
    by_contra hne
    have hy : (X u ^ (m+1)) t = 0 := by rw [hmax]; rfl
    have hn : (X u ^ m) t ≠ 0 := fun he => hu (by rw [he,map_zero])
    have hnot : (X u ^ m) t ∉ LinearMap.range (X v) ⊔ LinearMap.range (X u ^ (m+1)) := by
      rw [hmax,LinearMap.range_zero,sup_bot_eq]
      rintro ⟨a,ha⟩
      apply hu
      rw [← ha]
      exact LinearMap.congr_fun hφ a
    obtain ⟨P,Q,hc',he,_,hP,hQ,hpu,hqu⟩ :=
      BlockSplit.split_span (X v) (X u) (hc v u) m t ht hy hnot
    have hs := hsum v u ⟨η,hη,hne⟩ P Q hc'
      (fun x hx => show X v x ∈ P by rw [LinearMap.mem_ker.mp (hP hx)]; exact P.zero_mem)
      (fun x _ => hQ ⟨x,rfl⟩) hpu hqu
    rw [he,StringIndependent.dimension _ _ _ hy hn] at hs
    exact hp hs
  apply (hR v).mpr
  intro η hη u
  obtain ⟨a,ha,hw'⟩ := StringPencil.varies (X w) (X u) (hc w u) t φ m hw
  have h := test (w+a • u) (by simpa only [map_add,map_smul] using hw') η hη
  rw [map_add,map_smul,smul_eq_mul,test w hw η hη,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left ha

end RankCriteria.StringKernel

end
