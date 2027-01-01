-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Quiver

@[expose] public section
noncomputable section

namespace RankCriteria.SquareReduction

open Module

open RankCriteria.Quiver
universe u
variable {k : Type*} [Field k] {T : Type u} [AddCommGroup T] [Module k T] [FiniteDimensional k T]

private lemma splitSpace (W : Submodule k T) :
    ∃ (U : Submodule k T) (p : T →ₗ[k] U) (q : T →ₗ[k] W),
      (∀ v : U, p (v : T) = v) ∧
      (∀ w : W, p (w : T) = 0) ∧
      (∀ v : U, q (v : T) = 0) ∧
      (∀ w : W, q (w : T) = w) ∧
      (∀ t : T, (p t : T) + (q t : T) = t) ∧
      finrank k U + finrank k W = finrank k T := by
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let f : (U × W) →ₗ[k] T := U.subtype.coprod W.subtype
  have hf (z : U × W) : f z = (z.1 : T) + (z.2 : T) := rfl
  have hker (z : U × W) (h0 : f z = 0) : z = 0 := by
    rw [hf] at h0
    have hz : (z.1 : T) ∈ W ⊓ U := by
      refine ⟨?_, z.1.property⟩
      have hw : (0 : T) - (z.2 : T) ∈ W :=
        W.sub_mem W.zero_mem z.2.property
      rw [← h0, add_sub_cancel_right] at hw
      exact hw
    rw [hWU.inf_eq_bot, Submodule.mem_bot] at hz
    rw [hz, zero_add] at h0
    exact Prod.ext (Subtype.ext hz) (Subtype.ext h0)
  have hinj : Function.Injective f := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hab, sub_self]
  have hsurj : Function.Surjective f := by
    intro t
    have ht : t ∈ U ⊔ W := by
      rw [hWU.symm.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp ht
    exact ⟨(⟨v, hv⟩, ⟨w, hw⟩), hvw⟩
  let e : (U × W) ≃ₗ[k] T := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  let p : T →ₗ[k] U := (LinearMap.fst k U W).comp e.symm.toLinearMap
  let q : T →ₗ[k] W := (LinearMap.snd k U W).comp e.symm.toLinearMap
  have hu (v : U) : e.symm (v : T) = (v, 0) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change (v : T) = (v : T) + 0
    exact (add_zero _).symm
  have hw (w : W) : e.symm (w : T) = (0, w) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change (w : T) = 0 + (w : T)
    exact (zero_add _).symm
  refine ⟨U, p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact congrArg Prod.fst (hu v)
  · intro w
    exact congrArg Prod.fst (hw w)
  · intro v
    exact congrArg Prod.snd (hu v)
  · intro w
    exact congrArg Prod.snd (hw w)
  · intro t
    exact e.apply_symm_apply t
  · rw [← finrank_prod]
    exact e.finrank_eq

omit [FiniteDimensional k T] in
private lemma killsBlock (X Y Z : End k T)
    (hzx : Z * X = 0) (hzy : Z * Y = 0)
    {t : T} (ht : t ∈ block X Y) : Z t = 0 := by
  unfold block at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ht
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  have hs : Z (X s) = 0 := DFunLike.congr_fun hzx s
  have hv : Z (Y v) = 0 := DFunLike.congr_fun hzy v
  rw [map_add, hs, hv, zero_add]

omit [FiniteDimensional k T] in
private lemma preservesBlock (X Y A : End k T)
    (hax : Commute A X) (hay : Commute A Y)
    {t : T} (ht : t ∈ block X Y) : A t ∈ block X Y := by
  unfold block at ht ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ht
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  have hs : A (X s) = X (A s) := DFunLike.congr_fun hax.eq s
  have hv : A (Y v) = Y (A v) := DFunLike.congr_fun hay.eq v
  rw [map_add, hs, hv]
  exact Submodule.mem_sup.mpr
    ⟨X (A s), ⟨A s, rfl⟩, Y (A v), ⟨A v, rfl⟩, rfl⟩

omit [FiniteDimensional k T] in
private lemma indecomposableOfSplit {U W : Submodule k T}
    (p : T →ₗ[k] U) (q : T →ₗ[k] W)
    (hpu : ∀ v : U, p (v : T) = v)
    (hpw : ∀ w : W, p (w : T) = 0)
    (hqu : ∀ v : U, q (v : T) = 0)
    (hqw : ∀ w : W, q (w : T) = w)
    (X Y : End k T) (x y : U →ₗ[k] W)
    (hx : ∀ t : T, X t = (x (p t) : T))
    (hy : ∀ t : T, Y t = (y (p t) : T))
    (hi : NoSplit X Y) : Indecomposable x y := by
  intro P Q hc hP hQ
  let D : End k T :=
    U.subtype.comp (P.comp p) + W.subtype.comp (Q.comp q)
  have hd (t : T) : D t = (P (p t) : T) + (Q (q t) : T) := rfl
  have hdu (v : U) : D (v : T) = (P v : T) := by
    rw [hd, hpu, hqu, map_zero]
    exact add_zero _
  have hdw (w : W) : D (w : T) = (Q w : T) := by
    rw [hd, hpw, hqw, map_zero]
    exact zero_add _
  have hpd (t : T) : p (D t) = P (p t) := by
    rw [hd, map_add, hpu, hpw, add_zero]
  have hcomm (Z : End k T) (z : U →ₗ[k] W)
      (hz : ∀ t : T, Z t = (z (p t) : T))
      (hcomp : ∀ v : U, z (P v) = Q (z v)) : Commute D Z := by
    show D * Z = Z * D
    apply LinearMap.ext
    intro t
    change D (Z t) = Z (D t)
    rw [hz t, hdw, hz (D t), hpd, hcomp]
  have hdd : D * D = D := by
    apply LinearMap.ext
    intro t
    change D (D t) = D t
    have hp : P (P (p t)) = P (p t) := DFunLike.congr_fun hP (p t)
    have hq : Q (Q (q t)) = Q (q t) := DFunLike.congr_fun hQ (q t)
    rw [hd t, map_add, hdu, hdw, hp, hq]
  rcases hi D (hcomm X x hx hc.1) (hcomm Y y hy hc.2) hdd with hd0 | hd1
  · left
    constructor
    · apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact (hdu v).symm.trans (DFunLike.congr_fun hd0 (v : T))
    · apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact (hdw w).symm.trans (DFunLike.congr_fun hd0 (w : T))
  · right
    constructor
    · apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact (hdu v).symm.trans (DFunLike.congr_fun hd1 (v : T))
    · apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact (hdw w).symm.trans (DFunLike.congr_fun hd1 (w : T))

private lemma throughPower {E F : Type u}
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    (C : End k E) (D : End k F) (f : E →ₗ[k] F)
    (hf : ∀ t : E, f (C t) = D (f t)) (n : ℕ) (t : E) :
    f ((C ^ n) t) = (D ^ n) (f t) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ' C, pow_succ' D]
    change f (C ((C ^ n) t)) = D ((D ^ n) (f t))
    rw [hf, ih]

omit [FiniteDimensional k T] in
private lemma vanishesOnBlocks {U W : Submodule k T}
    (p : T →ₗ[k] U) (q : T →ₗ[k] W)
    (hpu : ∀ v : U, p (v : T) = v)
    (hpw : ∀ w : W, p (w : T) = 0)
    (hsum : ∀ t : T, (p t : T) + (q t : T) = t)
    (X Y : End k T) (x y : U →ₗ[k] W)
    (hx : ∀ t : T, X t = (x (p t) : T))
    (hy : ∀ t : T, Y t = (y (p t) : T))
    (hr : Rigid x y)
    (A : End k T) (hA : IsNilpotent A)
    (hax : Commute A X) (hay : Commute A Y)
    (hW : ∀ w : W, A (w : T) ∈ W) :
    (∀ w : W, A (w : T) = 0) ∧
    (∀ t : T, A t = (q (A t) : T)) := by
  let P : End k U := p.comp (A.comp U.subtype)
  let Q : End k W := (A.comp W.subtype).codRestrict W hW
  have hQ (w : W) : (Q w : T) = A (w : T) := rfl
  have hP (t : T) : p (A t) = P (p t) := by
    calc
      p (A t) = p (A ((p t : T) + (q t : T))) := by rw [hsum t]
      _ = p (A (p t : T)) := by
        rw [map_add, map_add, ← hQ (q t), hpw, add_zero]
      _ = P (p t) := rfl
  have hcomp (Z : End k T) (z : U →ₗ[k] W)
      (hz : ∀ t : T, Z t = (z (p t) : T))
      (hc : Commute A Z) (v : U) : z (P v) = Q (z v) := by
    apply Subtype.ext
    calc
      (z (P v) : T) = Z (A (v : T)) := (hz (A (v : T))).symm
      _ = A (Z (v : T)) := (DFunLike.congr_fun hc.eq (v : T)).symm
      _ = (Q (z v) : T) := by rw [hz (v : T), hpu, hQ]
  obtain ⟨n, hn⟩ := hA
  have hpNil : IsNilpotent P := by
    refine ⟨n, ?_⟩
    apply LinearMap.ext
    intro v
    have hv := throughPower A P p hP n (v : T)
    rw [hn, hpu] at hv
    exact hv.symm.trans (map_zero p)
  have hqNil : IsNilpotent Q := by
    refine ⟨n, ?_⟩
    apply LinearMap.ext
    intro w
    have hw := throughPower Q A W.subtype hQ n w
    rw [hn] at hw
    exact Subtype.ext hw
  obtain ⟨hp0, hq0⟩ :=
    hr P Q ⟨hcomp X x hx hax, hcomp Y y hy hay⟩ hpNil hqNil
  constructor
  · intro w
    exact (hQ w).symm.trans
      (congrArg (fun v : W => (v : T)) (DFunLike.congr_fun hq0 w))
  · intro t
    have ht := (hsum (A t)).symm
    rw [hP, hp0] at ht
    exact ht.trans (zero_add (q (A t) : T))

/-- Pass from a radical-square-zero module to two maps from its
top to its radical. -/
theorem reduce (X Y : End k T) (hxx : X*X = 0) (hxy : X*Y = 0)
    (hyx : Y*X = 0) (hyy : Y*Y = 0)
    (hod : Odd (finrank k T)) (hi : NoSplit X Y)
    (h : ∀ (U V : Type u) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (x y : U →ₗ[k] V), finrank k U ≠ finrank k V → Indecomposable x y → Rigid x y)
    (A B : End k T) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (hax : Commute A X) (hay : Commute A Y) (hbx : Commute B X) (hby : Commute B Y) :
    A * B = 0 := by
  let W := block X Y
  obtain ⟨U, p, q, hpu, hpw, hqu, hqw, hsum, hfin⟩ := splitSpace W
  have hdim : finrank k U ≠ finrank k W := by
    obtain ⟨n, hn⟩ := hod
    omega
  have hXW : LinearMap.range X ≤ W := by
    change LinearMap.range X ≤ LinearMap.range X ⊔ LinearMap.range Y
    exact le_sup_left
  have hYW : LinearMap.range Y ≤ W := by
    change LinearMap.range Y ≤ LinearMap.range X ⊔ LinearMap.range Y
    exact le_sup_right
  let x : U →ₗ[k] W :=
    (X.comp U.subtype).codRestrict W (fun v => hXW ⟨(v : T), rfl⟩)
  let y : U →ₗ[k] W :=
    (Y.comp U.subtype).codRestrict W (fun v => hYW ⟨(v : T), rfl⟩)
  have hfactor (Z : End k T) (hzx : Z * X = 0) (hzy : Z * Y = 0)
      (t : T) : Z t = Z (p t : T) := by
    calc
      Z t = Z ((p t : T) + (q t : T)) := by rw [hsum t]
      _ = Z (p t : T) := by
        rw [map_add, killsBlock X Y Z hzx hzy (q t).property, add_zero]
  have hx (t : T) : X t = (x (p t) : T) := hfactor X hxx hxy t
  have hy (t : T) : Y t = (y (p t) : T) := hfactor Y hyx hyy t
  have hind : Indecomposable x y :=
    indecomposableOfSplit p q hpu hpw hqu hqw X Y x y hx hy hi
  have hr : Rigid x y := h U W x y hdim hind
  have hA' := vanishesOnBlocks p q hpu hpw hsum X Y x y hx hy hr A hA hax hay
    (fun w => preservesBlock X Y A hax hay w.property)
  have hB' := vanishesOnBlocks p q hpu hpw hsum X Y x y hx hy hr B hB hbx hby
    (fun w => preservesBlock X Y B hbx hby w.property)
  apply LinearMap.ext
  intro t
  change A (B t) = 0
  rw [hB'.2 t, hA'.1]

end RankCriteria.SquareReduction

end
