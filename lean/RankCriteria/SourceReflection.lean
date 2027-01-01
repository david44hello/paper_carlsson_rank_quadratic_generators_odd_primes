-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Quiver

@[expose] public section
noncomputable section

namespace RankCriteria.SourceReflection

open Module

open RankCriteria.Quiver

universe u
variable {k : Type*} [Field k] {U V : Type u}
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private theorem linear_left_inverse {A B : Type u}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (hf : Function.Injective f) :
    ∃ g : B →ₗ[k] A, ∀ a, g (f a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f
    (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨g, fun a => ?_⟩
  first
  | exact DFunLike.congr_fun hg a
  | exact hg a

private theorem kernel_cases {A : Type u} [AddCommGroup A] [Module k A]
    (X Y : U →ₗ[k] V) (hi : Indecomposable X Y)
    (T : U →ₗ[k] A)
    (ht : ∀ a, T a = 0 → X a = 0 ∧ Y a = 0) :
    Function.Injective T ∨ (T = 0 ∧ (0 : End k V) = 1) := by
  let S := LinearMap.ker T
  obtain ⟨L, hL⟩ := linear_left_inverse S.subtype
    (fun _ _ h => Subtype.ext h)
  let P : End k U := S.subtype.comp L
  have hp (a : U) : T (P a) = 0 := (L a).property
  have hc : Compatible X Y P 0 :=
    ⟨fun a => (ht (P a) (hp a)).1, fun a => (ht (P a) (hp a)).2⟩
  have he : P * P = P := by
    apply LinearMap.ext
    intro a
    exact congrArg S.subtype (hL (L a))
  rcases hi P 0 hc he (mul_zero _) with ⟨hp0, _⟩ | ⟨hp1, h01⟩
  · left
    intro a b hab
    have h : a - b ∈ S := by
      change T (a - b) = 0
      rw [map_sub, hab, sub_self]
    have hf : P (a - b) = a - b :=
      congrArg S.subtype (hL ⟨a - b, h⟩)
    apply sub_eq_zero.mp
    exact hf.symm.trans (DFunLike.congr_fun hp0 (a - b))
  · right
    refine ⟨?_, h01⟩
    apply LinearMap.ext
    intro a
    have h := hp a
    rw [hp1] at h
    exact h

private theorem nilpotent_of_injective (P : End k U)
    (hinj : Function.Injective P) (hn : IsNilpotent P) :
    P = 0 := by
  obtain ⟨n, hn⟩ := hn
  have hk (a : U) (m : ℕ) (hm : (P ^ m) a = 0) : a = 0 := by
    induction m with
    | zero =>
      rw [pow_zero] at hm
      exact hm
    | succ m ih =>
      apply ih
      apply hinj
      rw [map_zero P]
      rw [pow_succ' P] at hm
      exact hm
  apply LinearMap.ext
  intro a
  exact hk (P a) n (DFunLike.congr_fun hn (P a))

private theorem source_cases (X Y : U →ₗ[k] V) (hi : Indecomposable X Y) :
    Function.Injective (X.prod Y) ∨ Rigid X Y := by
  have hker (a : U) (h : (X.prod Y) a = 0) : X a = 0 ∧ Y a = 0 :=
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases kernel_cases X Y hi (X.prod Y) hker with hj | ⟨hz, hv⟩
  · exact Or.inl hj
  · right
    intro P Q _ hp _
    constructor
    · rcases kernel_cases X Y hi P
        (fun a _ => hker a (DFunLike.congr_fun hz a)) with hinj | ⟨hp0, _⟩
      · exact nilpotent_of_injective P hinj hp
      · exact hp0
    · calc
        Q = Q * 1 := (mul_one Q).symm
        _ = Q * 0 := congrArg (fun T : End k V => Q * T) hv.symm
        _ = 0 := mul_zero Q

private theorem joint_compatible (X Y : U →ₗ[k] V)
    (P : End k U) (Q : End k V) :
    Compatible X Y P Q ↔
      ∀ a, (X.prod Y) (P a) = (Q.prodMap Q) ((X.prod Y) a) := by
  constructor
  · intro h a
    exact Prod.ext (h.1 a) (h.2 a)
  · intro h
    exact ⟨fun a => congrArg Prod.fst (h a),
      fun a => congrArg Prod.snd (h a)⟩

private theorem reflected_compatible {W : Type u}
    [AddCommGroup W] [Module k W]
    (π : (V × V) →ₗ[k] W) (Q : End k V) (R : End k W) :
    Compatible (π.comp (LinearMap.inl k V V))
      (π.comp (LinearMap.inr k V V)) Q R ↔
      ∀ z, π ((Q.prodMap Q) z) = R (π z) := by
  constructor
  · intro h
    rintro ⟨a, b⟩
    have ha := h.1 a
    have hb := h.2 b
    change π (Q a, 0) = R (π (a, 0)) at ha
    change π (0, Q b) = R (π (0, b)) at hb
    have hsum (c d : V) : (c, (0 : V)) + (0, d) = (c, d) :=
      Prod.ext (add_zero c) (zero_add d)
    change π (Q a, Q b) = R (π (a, b))
    rw [← hsum (Q a) (Q b), ← hsum a b, map_add π, map_add π,
      map_add R, ha, hb]
  · intro h
    constructor
    · intro a
      have ha := h (a, 0)
      change π (Q a, Q 0) = R (π (a, 0)) at ha
      rw [map_zero Q] at ha
      exact ha
    · intro b
      have hb := h (0, b)
      change π (Q 0, Q b) = R (π (0, b)) at hb
      rw [map_zero Q] at hb
      exact hb

private theorem reflected_indecomposable {W : Type u}
    [AddCommGroup W] [Module k W]
    (X Y : U →ₗ[k] V) (hi : Indecomposable X Y)
    (hj : Function.Injective (X.prod Y))
    (π : (V × V) →ₗ[k] W) (hs : Function.Surjective π)
    (hex : ∀ z, π z = 0 ↔ ∃ a, (X.prod Y) a = z) :
    Indecomposable (π.comp (LinearMap.inl k V V))
      (π.comp (LinearMap.inr k V V)) := by
  intro Q R hc hq _
  let J := X.prod Y
  let D := Q.prodMap Q
  have hπ : ∀ z, π (D z) = R (π z) :=
    (reflected_compatible π Q R).mp hc
  obtain ⟨L, hL⟩ := linear_left_inverse J hj
  let P : End k U := L.comp (D.comp J)
  have hp (a : U) : J (P a) = D (J a) := by
    have hzero : π (J a) = 0 := (hex (J a)).mpr ⟨a, rfl⟩
    have hz : π (D (J a)) = 0 := by
      rw [hπ, hzero, map_zero]
    obtain ⟨b, hb⟩ := (hex (D (J a))).mp hz
    change J b = D (J a) at hb
    change J (L (D (J a))) = D (J a)
    rw [← hb, hL]
  have hD (z : V × V) : D (D z) = D z :=
    Prod.ext (DFunLike.congr_fun hq z.1) (DFunLike.congr_fun hq z.2)
  have hpp : P * P = P := by
    apply LinearMap.ext
    intro a
    apply hj
    change J (P (P a)) = J (P a)
    rw [hp, hp, hD]
  have hcomp : Compatible X Y P Q :=
    (joint_compatible X Y P Q).mpr hp
  rcases hi P Q hcomp hpp hq with ⟨_, h0⟩ | ⟨_, h1⟩
  · left
    refine ⟨h0, ?_⟩
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := hs w
    have hd : D z = 0 := by
      change (Q z.1, Q z.2) = (0, 0)
      rw [h0] <;> rfl
    exact (hπ z).symm.trans ((congrArg π hd).trans (map_zero π))
  · right
    refine ⟨h1, ?_⟩
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := hs w
    have hd : D z = z := by
      change (Q z.1, Q z.2) = z
      rw [h1] <;> rfl
    exact (hπ z).symm.trans (congrArg π hd)

private theorem quotient_nilpotent {W : Type u}
    [AddCommGroup W] [Module k W]
    (π : (V × V) →ₗ[k] W) (hs : Function.Surjective π)
    (Q : End k V) (R : End k W)
    (h : ∀ z, π ((Q.prodMap Q) z) = R (π z))
    (hq : IsNilpotent Q) : IsNilpotent R := by
  obtain ⟨n, hn⟩ := hq
  have hpow (m : ℕ) (a b : V) :
      (R ^ m) (π (a, b)) = π ((Q ^ m) a, (Q ^ m) b) := by
    induction m with
    | zero =>
      rw [pow_zero, pow_zero] <;> rfl
    | succ m ih =>
      rw [pow_succ' R, pow_succ' Q]
      change R ((R ^ m) (π (a, b))) = π (Q ((Q ^ m) a), Q ((Q ^ m) b))
      rw [ih]
      exact (h ((Q ^ m) a, (Q ^ m) b)).symm
  refine ⟨n, ?_⟩
  apply LinearMap.ext
  intro w
  obtain ⟨⟨a, b⟩, rfl⟩ := hs w
  rw [hpow, hn]
  exact map_zero π

/-- Reflection at the source when the joint domain is larger. -/
theorem reflect (X Y : U →ₗ[k] V) (hi : Indecomposable X Y)
    (hd : finrank k V < finrank k U)
    (ih : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (x y : V →ₗ[k] W), finrank k W < finrank k V → Indecomposable x y → Rigid x y) :
    Rigid X Y := by
  rcases source_cases X Y hi with hj | hr
  · let S : Submodule k (V × V) := LinearMap.range (X.prod Y)
    let W := (V × V) ⧸ S
    let π : (V × V) →ₗ[k] W := S.mkQ
    have hs : Function.Surjective π := S.mkQ_surjective
    have hex (z : V × V) : π z = 0 ↔ ∃ a, (X.prod Y) a = z := by
      change z ∈ LinearMap.ker S.mkQ ↔ z ∈ S
      rw [Submodule.ker_mkQ]
    have hdW : finrank k W < finrank k V := by
      have hsum : finrank k W + finrank k S = finrank k (V × V) :=
        S.finrank_quotient_add_finrank
      have hS : finrank k S = finrank k U :=
        (LinearEquiv.ofInjective (X.prod Y) hj).finrank_eq.symm
      rw [hS, Module.finrank_prod] at hsum
      omega
    have hir := reflected_indecomposable X Y hi hj π hs hex
    have hrig := ih W (π.comp (LinearMap.inl k V V))
      (π.comp (LinearMap.inr k V V)) hdW hir
    intro P Q hc _ hq
    have hp := (joint_compatible X Y P Q).mp hc
    have hdesc : S ≤ LinearMap.ker (π.comp (Q.prodMap Q)) := by
      intro z hz
      obtain ⟨a, rfl⟩ := hz
      change π ((Q.prodMap Q) ((X.prod Y) a)) = 0
      exact (hex _).mpr ⟨P a, hp a⟩
    let R : End k W := S.liftQ (π.comp (Q.prodMap Q)) hdesc
    have hπ : ∀ z, π ((Q.prodMap Q) z) = R (π z) := fun _ => rfl
    have hnR : IsNilpotent R := quotient_nilpotent π hs Q R hπ hq
    have hq0 : Q = 0 :=
      (hrig Q R ((reflected_compatible π Q R).mpr hπ) hq hnR).1
    refine ⟨?_, hq0⟩
    apply LinearMap.ext
    intro a
    apply hj
    change (X.prod Y) (P a) = (X.prod Y) 0
    rw [hp, hq0, map_zero] <;> rfl
  · exact hr

end RankCriteria.SourceReflection

end
