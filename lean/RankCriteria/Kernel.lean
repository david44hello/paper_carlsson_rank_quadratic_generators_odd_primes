-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.FullSpectrum
public import RankCriteria.Orbit
public import RankCriteria.RankBound
public import RankCriteria.ChainKill

@[expose] public section
noncomputable section

namespace RankCriteria.Kernel

open Module

variable {k T D : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The full spectral operator supplies the rank inequality without choosing
a Jordan basis. -/
theorem dimension (x z K Y : End k T)
    (hxz : x * z = 0) (hzx : z * x = 0)
    (hm : x * K - K * x - (z * Y - Y * z) = 1) :
    p ∣ finrank k T ∧
    finrank k T ≤ finrank k (LinearMap.range x) +
      finrank k (LinearMap.range z) + finrank k T / p ∧
    ∀ a, finrank k ((x * K + Y * z).maxGenEigenspace a) ≤ finrank k T / p := by
  have h := Orbit.multiplicities p 1 (x * K + Y * z)
    (FullSpectrum.fullSpectrum (p := p) x z K Y hxz hzx hm) (fun _ => one_dvd _)
  have hb (a : k) : finrank k ((x * K + Y * z).maxGenEigenspace a) ≤ finrank k T / p :=
    (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mpr
      ((Nat.mul_comm _ _).trans_le (h.2 a))
  exact ⟨by simpa using h.1, RankBound.rank_bound x z K Y _ (hb 0), hb⟩

/-- A mixed partner need commute with the spectral operator only on ker z. -/
theorem on_kernel (x z K Y A B : End k T)
    (hzx : x * z = 0) (hax : Commute A x) (haz : Commute A z)
    (hm : A * K - K * A = z * B - B * z)
    (t : T) (ht : z t = 0) :
    (x * K + Y * z) (A t) = A ((x * K + Y * z) t) := by
  have hza : z (A t) = 0 := by
    rw [show z (A t) = A (z t) from DFunLike.congr_fun haz.symm.eq t, ht, map_zero]
  have hrel : A (K t) - K (A t) = z (B t) - B (z t) :=
    DFunLike.congr_fun hm t
  have hkill : x (z (B t)) = 0 := DFunLike.congr_fun hzx (B t)
  have he := congrArg x hrel
  simp only [map_sub, ht, map_zero, hkill, sub_zero, sub_eq_zero] at he
  simp only [LinearMap.add_apply, Module.End.mul_apply, ht, hza, map_zero, add_zero]
  exact he.symm.trans (DFunLike.congr_fun hax.symm.eq (K t))

/-- A product of N/p commuting nilpotents from the kernel of the
detecting contraction vanishes on the full kernel of the second operator. -/
theorem kill_kernel (X Y : D → End k T) (η : D → D → k) (u v : D)
    (hcomm : ∀ a b, Commute (X a) (X b))
    (hnil : ∀ a, IsNilpotent (X a))
    (hm : ∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (hd : η u v = 1) (hz : X u * X v = 0)
    (l : List {a : D // η a v = 0}) (hl : finrank k T / p ≤ l.length) :
    ∀ t : T, X v t = 0 → (l.map fun a => X a.val).prod t = 0 := by
  have rev := (hcomm v u).eq.trans hz
  have h := dimension p (X u) (X v) (Y v) (Y u) hz rev (by rw [hm, hd, one_smul])
  let P := X u * Y v + Y u * X v
  let S := LinearMap.ker (X v)
  have stable (a : D) (t : T) (ht : t ∈ S) : X v (X a t) = 0 := by
    rw [show X v (X a t) = X a (X v t) from DFunLike.congr_fun (hcomm _ _).eq t,
      LinearMap.mem_ker.mp ht, map_zero]
  apply ChainKill.spectral S (fun a : {a : D // η a v = 0} => X a.val)
    (fun _ _ => hcomm _ _) (fun _ => hnil _) (fun a => stable a.val) P
    ?_ ?_ l (fun a => (h.2.2 a).trans hl)
  · intro t ht
    change X v (X u (Y v t) + Y u (X v t)) = 0
    rw [LinearMap.mem_ker.mp ht, map_zero, add_zero]
    exact DFunLike.congr_fun rev (Y v t)
  · intro a t ht
    apply on_kernel _ _ _ _ _ (Y a.val) hz (hcomm _ _) (hcomm _ _) _ t (LinearMap.mem_ker.mp ht)
    exact sub_eq_zero.mp (by rw [hm, a.property, zero_smul])

/-- In particular the product kills the image of the first operator. -/
theorem kills_image (X Y : D → End k T) (η : D → D → k) (u v : D)
    (hcomm : ∀ a b, Commute (X a) (X b))
    (hnil : ∀ a, IsNilpotent (X a))
    (hm : ∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (hd : η u v = 1) (hz : X u * X v = 0)
    (l : List {a : D // η a v = 0}) (hl : finrank k T / p ≤ l.length) :
    (l.map fun a => X a.val).prod * X u = 0 := by
  ext t
  exact kill_kernel p X Y η u v hcomm hnil hm hd hz l hl (X u t)
    (DFunLike.congr_fun ((hcomm v u).eq.trans hz) t)

end RankCriteria.Kernel

end
