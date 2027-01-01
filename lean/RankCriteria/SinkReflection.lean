-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Quiver

@[expose] public section
noncomputable section

namespace RankCriteria.SinkReflection

open Module

open RankCriteria.Quiver

universe u
variable {k : Type*} [Field k] {U V : Type u}
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]

open Submodule in
private theorem exists_projection (S : Submodule k V) :
    ∃ E : End k V, (∀ v, E v ∈ S) ∧ ∀ v ∈ S, E v = v := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  have decomp (v : V) : ∃ a : V, a ∈ S ∧ v - a ∈ T := by
    have hv : v ∈ S ⊔ T := by simp [hT.sup_eq_top]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
    refine ⟨a, ha, ?_⟩
    rw [← hab, add_sub_cancel_left]
    exact hb
  let e : V → V := fun v => Classical.choose (decomp v)
  have he (v : V) : e v ∈ S := (Classical.choose_spec (decomp v)).1
  have hr (v : V) : v - e v ∈ T := (Classical.choose_spec (decomp v)).2
  have uniq (v a : V) (ha : a ∈ S) (ht : v - a ∈ T) : e v = a := by
    have hz : e v - a ∈ S ⊓ T := by
      refine ⟨S.sub_mem (he v) ha, ?_⟩
      rw [show e v - a = (v - a) - (v - e v) by abel]
      exact T.sub_mem ht (hr v)
    rw [hT.inf_eq_bot, Submodule.mem_bot] at hz
    exact sub_eq_zero.mp hz
  let E : End k V :=
    { toFun := e
      map_add' := by
        intro v w
        change e (v + w) = e v + e w
        apply uniq _ _ (S.add_mem (he v) (he w))
        rw [show v + w - (e v + e w) = (v - e v) + (w - e w) by abel]
        exact T.add_mem (hr v) (hr w)
      map_smul' := by
        intro c v
        change e (c • v) = c • e v
        apply uniq _ _ (S.smul_mem c (he v))
        rw [← smul_sub]
        exact T.smul_mem c (hr v) }
  refine ⟨E, he, ?_⟩
  intro v hv
  apply uniq v v hv
  rw [sub_self]
  exact T.zero_mem

private theorem range_cases {W : Type u} [AddCommGroup W] [Module k W]
    (X Y : U →ₗ[k] V) (hi : Indecomposable X Y) (H : W →ₗ[k] V)
    (hx : ∀ u, X u ∈ LinearMap.range H)
    (hy : ∀ u, Y u ∈ LinearMap.range H) :
    ((1 : End k U) = 0 ∧ H = 0) ∨ Function.Surjective H := by
  obtain ⟨E, hmem, hfix⟩ := exists_projection (LinearMap.range H)
  have hc : Compatible X Y 1 E := by
    constructor
    · intro u
      exact (hfix (X u) (hx u)).symm
    · intro u
      exact (hfix (Y u) (hy u)).symm
  have he : E * E = E := by
    apply LinearMap.ext
    intro v
    exact hfix (E v) (hmem v)
  rcases hi 1 E hc (one_mul _) he with ⟨hu, hE⟩ | ⟨_, hE⟩
  · left
    refine ⟨hu, ?_⟩
    apply LinearMap.ext
    intro w
    have hw := hfix (H w) ⟨w, rfl⟩
    rw [hE] at hw
    exact hw.symm
  · right
    rw [hE] at hmem
    intro v
    exact hmem v

private theorem nilpotent_surjective_zero (Q : End k V)
    (hn : IsNilpotent Q) (hs : Function.Surjective Q) : Q = 0 := by
  obtain ⟨n, hn⟩ := hn
  have hsurj (m : ℕ) : Function.Surjective (Q ^ m : End k V) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact fun v => ⟨v, rfl⟩
    | succ m hm =>
      rw [pow_succ']
      exact hs.comp hm
  have hz := hsurj n
  rw [hn] at hz
  apply LinearMap.ext
  intro v
  obtain ⟨w, hw⟩ := hz v
  change Q v = 0
  rw [← hw]
  exact map_zero Q

private theorem rigid_zero_source (X Y : U →ₗ[k] V)
    (hi : Indecomposable X Y) (hu : (1 : End k U) = 0) :
    Rigid X Y := by
  intro P Q _ _ hn
  have hz (u : U) : u = 0 := LinearMap.congr_fun hu u
  have hx (u : U) : X u ∈ LinearMap.range Q := by
    rw [hz u, map_zero]
    exact (LinearMap.range Q).zero_mem
  have hy (u : U) : Y u ∈ LinearMap.range Q := by
    rw [hz u, map_zero]
    exact (LinearMap.range Q).zero_mem
  constructor
  · calc
      P = P * 1 := (mul_one P).symm
      _ = 0 := by rw [hu, mul_zero]
  · rcases range_cases X Y hi Q hx hy with ⟨_, hQ⟩ | hs
    · exact hQ
    · exact nilpotent_surjective_zero Q hn hs

private theorem descend (F : U →ₗ[k] V) (A : End k U)
    (hs : Function.Surjective F)
    (hk : ∀ z, F z = 0 → F (A z) = 0) :
    ∃ Q : End k V, ∀ z, Q (F z) = F (A z) := by
  let g : V → U := fun v => Classical.choose (hs v)
  have hg (v : V) : F (g v) = v := Classical.choose_spec (hs v)
  have he (z : U) : F (A (g (F z))) = F (A z) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    apply hk
    rw [map_sub, hg, sub_self]
  let Q : End k V :=
    { toFun := fun v => F (A (g v))
      map_add' := by
        intro v w
        obtain ⟨a, rfl⟩ := hs v
        obtain ⟨b, rfl⟩ := hs w
        change F (A (g (F a + F b))) =
          F (A (g (F a))) + F (A (g (F b)))
        rw [← map_add F a b, he (a + b), he a, he b, map_add, map_add]
      map_smul' := by
        intro c v
        obtain ⟨a, rfl⟩ := hs v
        change F (A (g (c • F a))) = c • F (A (g (F a)))
        rw [← map_smul F c a, he (c • a), he a, map_smul, map_smul] }
  exact ⟨Q, he⟩

private def diagonal (P : End k U) : End k (U × U) :=
  (P.comp (LinearMap.fst k U U)).prod (P.comp (LinearMap.snd k U U))

private def fstKer (F : (U × U) →ₗ[k] V) :
    LinearMap.ker F →ₗ[k] U :=
  (LinearMap.fst k U U).comp (LinearMap.ker F).subtype

private def sndKer (F : (U × U) →ₗ[k] V) :
    LinearMap.ker F →ₗ[k] U :=
  (LinearMap.snd k U U).comp (LinearMap.ker F).subtype

private theorem compatible_pow {X Y : U →ₗ[k] V}
    {P : End k U} {Q : End k V}
    (h : Compatible X Y P Q) (n : ℕ) :
    Compatible X Y (P ^ n) (Q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n hn =>
    rw [pow_succ', pow_succ']
    constructor
    · intro u
      change X (P ((P ^ n) u)) = Q ((Q ^ n) (X u))
      rw [h.1, hn.1]
    · intro u
      change Y (P ((P ^ n) u)) = Q ((Q ^ n) (Y u))
      rw [h.2, hn.2]

private theorem reflected_indecomposable (X Y : U →ₗ[k] V)
    (hi : Indecomposable X Y) (hs : Function.Surjective (X.coprod Y)) :
    Indecomposable (fstKer (X.coprod Y)) (sndKer (X.coprod Y)) := by
  let F := X.coprod Y
  intro R P hc _ hP
  have hk (z : U × U) (hz : F z = 0) : F (diagonal P z) = 0 := by
    let w : LinearMap.ker F := ⟨z, hz⟩
    have he : (R w).val = diagonal P z := by
      apply Prod.ext
      · exact hc.1 w
      · exact hc.2 w
    rw [← he]
    exact (R w).property
  obtain ⟨Q, hQ⟩ := descend F (diagonal P) hs hk
  have hcomp : Compatible X Y P Q := by
    constructor
    · intro a
      have h := hQ (a, 0)
      change Q (X a + Y 0) = X (P a) + Y (P 0) at h
      simpa only [map_zero, add_zero] using h.symm
    · intro a
      have h := hQ (0, a)
      change Q (X 0 + Y a) = X (P 0) + Y (P a) at h
      simpa only [map_zero, zero_add] using h.symm
  have hQQ : Q * Q = Q := by
    apply LinearMap.ext
    intro v
    obtain ⟨z, rfl⟩ := hs v
    change Q (Q (F z)) = Q (F z)
    rw [hQ z, hQ (diagonal P z)]
    have hPP (a : U) : P (P a) = P a := LinearMap.congr_fun hP a
    apply congrArg F
    apply Prod.ext
    · exact hPP z.1
    · exact hPP z.2
  rcases hi P Q hcomp hP hQQ with ⟨hp, _⟩ | ⟨hp, _⟩
  · left
    refine ⟨?_, hp⟩
    rw [hp] at hc
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    apply Prod.ext
    · exact hc.1 w
    · exact hc.2 w
  · right
    refine ⟨?_, hp⟩
    rw [hp] at hc
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    apply Prod.ext
    · exact hc.1 w
    · exact hc.2 w

private theorem rigid_of_reflected (X Y : U →ₗ[k] V)
    (hs : Function.Surjective (X.coprod Y))
    (hr : Rigid (fstKer (X.coprod Y)) (sndKer (X.coprod Y))) :
    Rigid X Y := by
  let F := X.coprod Y
  intro P Q hc hP _
  have hF (z : U × U) : F (diagonal P z) = Q (F z) := by
    change X (P z.1) + Y (P z.2) = Q (X z.1 + Y z.2)
    rw [hc.1, hc.2, map_add]
  let R : End k (LinearMap.ker F) :=
    ((diagonal P).comp (LinearMap.ker F).subtype).codRestrict
      (LinearMap.ker F) (by
        intro w
        change F (diagonal P w.val) = 0
        rw [hF, show F w.val = 0 from w.property, map_zero])
  have hRP : Compatible (fstKer F) (sndKer F) R P :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  have hR : IsNilpotent R := by
    obtain ⟨n, hn⟩ := hP
    refine ⟨n, ?_⟩
    have hh := compatible_pow hRP n
    rw [hn] at hh
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    apply Prod.ext
    · exact hh.1 w
    · exact hh.2 w
  obtain ⟨_, hp⟩ := hr R P hRP hR hP
  refine ⟨hp, ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨z, rfl⟩ := hs v
  change Q (F z) = 0
  rw [← hF z, hp]
  change F (0, 0) = 0
  exact map_zero F

/-- Reflection at the target when the common codomain is larger. -/
theorem reflect (X Y : U →ₗ[k] V) (hi : Indecomposable X Y)
    (hd : finrank k U < finrank k V)
    (ih : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (x y : W →ₗ[k] U), finrank k W < finrank k U → Indecomposable x y → Rigid x y) :
    Rigid X Y := by
  let F := X.coprod Y
  have hx (a : U) : X a ∈ LinearMap.range F := by
    refine ⟨(a, 0), ?_⟩
    change X a + Y 0 = X a
    rw [map_zero, add_zero]
  have hy (a : U) : Y a ∈ LinearMap.range F := by
    refine ⟨(0, a), ?_⟩
    change X 0 + Y a = Y a
    rw [map_zero, zero_add]
  rcases range_cases X Y hi F hx hy with ⟨hu, _⟩ | hs
  · exact rigid_zero_source X Y hi hu
  · have hdim : finrank k (LinearMap.ker F) < finrank k U := by
      have h := F.finrank_range_add_finrank_ker
      have ht : LinearMap.range F = ⊤ := LinearMap.range_eq_top.mpr hs
      rw [ht, finrank_top, Module.finrank_prod] at h
      omega
    have hind : Indecomposable (fstKer F) (sndKer F) :=
      reflected_indecomposable X Y hi hs
    have hr := ih (LinearMap.ker F) (fstKer F) (sndKer F) hdim hind
    exact rigid_of_reflected X Y hs hr

end RankCriteria.SinkReflection

end
