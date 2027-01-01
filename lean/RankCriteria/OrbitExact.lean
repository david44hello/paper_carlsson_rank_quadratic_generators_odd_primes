-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Rotation
public import RankCriteria.CyclicGenerator
public import RankCriteria.CyclicNorm
public import RankCriteria.OrbitMarker
public import RankCriteria.OrbitPrimitive

@[expose] public section
noncomputable section

namespace RankCriteria.OrbitExact

open Module

open Rotation
variable {k X A : Type*} [Field k] [Fintype X]

private theorem periodic (τ : Equiv.Perm X) (p : ℕ) (ht : τ ^ p = 1)
    (f : X → k) (x : X) : (pull k τ ^ p) f x = f x := by
  simp [power,ht]

theorem exactness (p : ℕ) (hp : 2 ≤ p) (τ : Equiv.Perm X) (ht : τ ^ p = 1)
    (pureRow : A → X) (hfix : ∀ a, τ (pureRow a) = pureRow a)
    (hfree : ∀ x, x ∉ Set.range pureRow →
      Set.InjOn (fun j : ℕ => (τ^j) x) (Finset.range p : Set ℕ))
    [Fact p.Prime] [CharP k p] (a : ℕ) (ha : (a:k) ≠ 0) (n : ℕ) (b : X → k)
    (hb : differential k p a τ n b = 0) (hpure : ∀ u, b (pureRow u) = 0) :
    b ∈ LinearMap.range (differential k p a τ (n+1)) := by
  let R := pull k τ
  let z := average k p a τ
  have hnil : (R - 1)^p = 0 := by
    have hr : R^p = 1 := LinearMap.ext fun f => funext fun x => periodic τ p ht f x
    have h : (R-1)^(p-1)*(R-1) = 0 := by
      rw [CyclicNorm.norm, geom_sum_mul,hr,sub_self]
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
  obtain ⟨U, hc, hu, he, _⟩ := CyclicGenerator.factor p R hnil a ha
  change z = _ at he
  have hu' : Function.Bijective U := by
    obtain ⟨u,rfl⟩ := hu
    exact ⟨fun x y h => by
      have hh := congrArg (fun l => (↑(u⁻¹) : End k (X → k)) l) h
      change ((↑(u⁻¹) : End k (X → k)) * ↑u) x =
        ((↑(u⁻¹) : End k (X → k)) * ↑u) y at hh
      simpa using hh, fun x => ⟨(↑(u⁻¹) : End k (X → k)) x, by
        change ((↑u : End k (X → k)) * ↑(u⁻¹)) x = x
        simp⟩⟩
  obtain ⟨m,hm⟩ := OrbitMarker.mark (k := k) p hp τ ht pureRow hfix hfree
  have hsum (f : X → k) (x : X) :
      ((R-1)^(p-1)) f x = ∑ j ∈ Finset.range p, f ((τ^j) x) := by
    rw [CyclicNorm.norm]
    simp only [LinearMap.sum_apply, Finset.sum_apply, R, power]
  by_cases hn : Even n
  · have hn' : ¬ Even (n+1) := by simp [Nat.even_add_one, hn]
    rw [differential, if_pos hn] at hb
    rw [differential, if_neg hn']
    have hzu : z = U * (R-1) := he.trans (hc.sub_left (Commute.one_left U)).eq
    change z b = 0 at hb
    rw [hzu,Module.End.mul_apply] at hb
    have hdiff := hu'.1 (hb.trans (map_zero _).symm)
    have hfixb : ∀ x, b (τ x) = b x := fun x => sub_eq_zero.mp (congrFun hdiff x)
    have hpowb (x : X) (j : ℕ) : b ((τ^j) x) = b x := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,hfixb,ih]
    refine ⟨fun x => m x * b x, ?_⟩
    funext x
    rw [hsum]
    simp only [hpowb,← Finset.sum_mul]
    by_cases hx : x ∈ Set.range pureRow
    · obtain ⟨i,rfl⟩ := hx
      simp [hpure]
    · rw [hm x hx,one_mul]
  · have hn' : Even (n+1) := by simp [Nat.even_add_one, hn]
    rw [differential, if_neg hn] at hb
    rw [differential, if_pos hn']
    change b ∈ LinearMap.range z
    rw [he]
    obtain ⟨c,hc⟩ := OrbitPrimitive.difference p τ ht pureRow hfix m hm b hpure
      (fun x => (hsum b x).symm.trans (congrFun hb x))
    obtain ⟨g,hg⟩ := hu'.2 c
    refine ⟨g,?_⟩
    rw [Module.End.mul_apply,hg]
    exact funext hc

end RankCriteria.OrbitExact

end
