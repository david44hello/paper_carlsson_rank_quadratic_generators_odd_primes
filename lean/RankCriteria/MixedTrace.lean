-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.MixedTrace

open Module

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private theorem exists_projection (P Q : Submodule k T) (hc : IsCompl P Q) :
    ∃ proj : T →ₗ[k] P, ∀ (t : T) (u : P),
      proj t = u ↔ t - (u : T) ∈ Q := by
  classical
  have decomp : ∀ t : T, ∃ u : P, t - (u : T) ∈ Q := by
    intro t
    have ht : t ∈ P ⊔ Q := by
      rw [hc.sup_eq_top]
      simp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ht
    refine ⟨⟨a, ha⟩, ?_⟩
    change a + b - a ∈ Q
    rw [show a + b - a = b by abel]
    exact hb
  choose r hr using decomp
  have unique (t : T) (u : P) (hu : t - (u : T) ∈ Q) : r t = u := by
    apply Subtype.ext
    change (r t : T) = (u : T)
    apply sub_eq_zero.mp
    have hm : (r t : T) - (u : T) ∈ P ⊓ Q := by
      refine ⟨P.sub_mem (r t).property u.property, ?_⟩
      rw [show (r t : T) - (u : T) =
        (t - (u : T)) - (t - (r t : T)) by abel]
      exact Q.sub_mem hu (hr t)
    rw [hc.inf_eq_bot] at hm
    simpa using hm
  let proj : T →ₗ[k] P :=
    { toFun := r
      map_add' := by
        intro a b
        apply unique
        change a + b - ((r a : T) + (r b : T)) ∈ Q
        rw [show a + b - ((r a : T) + (r b : T)) =
          (a - (r a : T)) + (b - (r b : T)) by abel]
        exact Q.add_mem (hr a) (hr b)
      map_smul' := by
        intro c a
        apply unique
        change c • a - c • (r a : T) ∈ Q
        rw [← smul_sub]
        exact Q.smul_mem c (hr a) }
  refine ⟨proj, ?_⟩
  intro t u
  constructor
  · intro hu
    rw [← hu]
    exact hr t
  · exact unique t u

theorem summand (p : ℕ) [CharP k p] (x y K H : End k T)
    (h : x*K - K*x - (y*H - H*y) = 1)
    (P Q : Submodule k T) (hc : IsCompl P Q)
    (hpx : P ≤ P.comap x) (hqx : Q ≤ Q.comap x)
    (hpy : P ≤ P.comap y) (hqy : Q ≤ Q.comap y) :
    p ∣ finrank k P := by
  obtain ⟨proj, hproj⟩ := exists_projection P Q hc
  have hfix (u : P) : proj (u : T) = u := by
    apply (hproj _ u).mpr
    rw [sub_self]
    exact Q.zero_mem
  let compress (z : End k T) : End k P := proj.comp (z.comp P.subtype)
  have hincl (z : End k T) (hp : P ≤ P.comap z) (u : P) :
      (compress z u : T) = z (u : T) := by
    have hz : z (u : T) ∈ P := hp u.property
    exact congrArg (fun v : P => (v : T)) (hfix ⟨z (u : T), hz⟩)
  have hleft (z : End k T) (hp : P ≤ P.comap z) (hq : Q ≤ Q.comap z)
      (t : T) : proj (z t) = compress z (proj t) := by
    apply (hproj _ _).mpr
    rw [hincl z hp, ← map_sub]
    exact hq ((hproj t (proj t)).mp rfl)
  have hcomm (z A : End k T) (hp : P ≤ P.comap z) (hq : Q ≤ Q.comap z) :
      compress (z * A - A * z) =
        compress z * compress A - compress A * compress z := by
    apply LinearMap.ext
    intro u
    change proj (z (A (u : T)) - A (z (u : T))) =
      compress z (proj (A (u : T))) - proj (A (compress z u : T))
    rw [map_sub, hleft z hp hq, hincl z hp]
  have hcompressed :
      compress x * compress K - compress K * compress x -
        (compress y * compress H - compress H * compress y) = 1 := by
    rw [← hcomm x K hpx hqx, ← hcomm y H hpy hqy]
    apply LinearMap.ext
    intro u
    change proj ((x * K - K * x) (u : T)) -
      proj ((y * H - H * y) (u : T)) = u
    rw [← map_sub]
    change proj ((x * K - K * x - (y * H - H * y)) (u : T)) = u
    rw [h]
    exact hfix u
  have trace_comm (f g : End k P) :
      LinearMap.trace k P (f * g - g * f) = 0 := by
    rw [map_sub, sub_eq_zero]
    apply LinearMap.trace_mul_comm
  have ht := congrArg (LinearMap.trace k P) hcompressed
  rw [map_sub, trace_comm, trace_comm, sub_zero, LinearMap.trace_one] at ht
  exact (CharP.cast_eq_zero_iff k p _).mp ht.symm

end RankCriteria.MixedTrace

end
