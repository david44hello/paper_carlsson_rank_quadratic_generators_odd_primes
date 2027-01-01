-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import Mathlib
@[expose] public section
noncomputable section
namespace RankCriteria.Division

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {R : Type*} [CommRing R] (J : Ideal R) (q : ℕ)
variable (W : Type*) [AddCommGroup W] [Module R W]

section

variable {J q W}

private lemma solve_division {x : J} (hx : Generates J W x)
    (s : J) (w : W) : ∃ v : W, x.val • v = s.val • w := by
  have h : s.val • w ∈ LinearMap.range (mulBy W x.val) := by
    rw [show LinearMap.range (mulBy W x.val) = J • (⊤ : Submodule R W) from hx]
    exact Submodule.smul_mem_smul s.property (by simp)
  exact h

private lemma proj_surjective :
    Function.Surjective (proj J q W) :=
  Submodule.mkQ_surjective _

private lemma proj_zero {w : W} (h : w ∈ denominator J q W) :
    proj J q W w = 0 := by
  unfold proj
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact h

private lemma proj_eq {v w : W} (h : v - w ∈ denominator J q W) :
    proj J q W v = proj J q W w := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact proj_zero h

private lemma chain_plateau (k : Type*) [Field k] [Algebra k R]
    [Module k W] [IsScalarTower k R W] [FiniteDimensional k W]
    (S : ℕ → Submodule R W) (hS : Monotone S) (b : ℕ)
    (hb : ∀ i, Module.finrank k ↥(S i) < Module.finrank k ↥(S 0) + b) :
    ∃ i < b, S (i + 1) ≤ S i := by
  by_contra h
  have hg : ∀ i, i ≤ b →
      Module.finrank k ↥(S 0) + i ≤ Module.finrank k ↥(S i) := by
    intro i
    induction i with
    | zero =>
        intro _
        simp
    | succ i ih =>
        intro hi
        have hlt : Module.finrank k ↥(S i) < Module.finrank k ↥(S (i + 1)) := by
          by_contra! hn
          have hle : (S i).restrictScalars k ≤ (S (i + 1)).restrictScalars k :=
            hS (Nat.le_succ i)
          have he := Submodule.eq_of_le_of_finrank_le hle hn
          exact h ⟨i, hi, he.ge⟩
        have := ih (by omega)
        omega
  exact (Nat.not_lt_of_ge (hg b le_rfl)) (hb b)

private lemma image_codimension (k : Type*) [Field k] [Algebra k R]
    [Module k W] [IsScalarTower k R W] [FiniteDimensional k W]
    (X : Module.End R W) (D P : Submodule R W)
    (hP : LinearMap.range X = P) :
    Module.finrank k ↥D ≤
      Module.finrank k ↥(D.map X) + Module.finrank k (W ⧸ P) := by
  letI : Module.Finite k ↥D :=
    inferInstanceAs (Module.Finite k ↥(D.restrictScalars k))
  letI : Module.Finite k ↥(LinearMap.ker X) :=
    inferInstanceAs (Module.Finite k ↥((LinearMap.ker X).restrictScalars k))
  let Z := X.comp D.subtype
  let inc : LinearMap.ker Z →ₗ[R] LinearMap.ker X :=
    (D.subtype.comp (LinearMap.ker Z).subtype).codRestrict
      (LinearMap.ker X) (fun w => w.property)
  have hi : Function.Injective inc := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun z : LinearMap.ker X => z.val) h
    exact he
  have hk : Module.finrank k ↥(LinearMap.ker Z) ≤
      Module.finrank k ↥(LinearMap.ker X) :=
    LinearMap.finrank_le_finrank_of_injective
      (show Function.Injective (inc.restrictScalars k) from hi)
  have hd : Module.finrank k ↥(LinearMap.range Z) +
      Module.finrank k ↥(LinearMap.ker Z) = Module.finrank k ↥D :=
    LinearMap.finrank_range_add_finrank_ker (Z.restrictScalars k)
  have hw : Module.finrank k ↥(LinearMap.range X) +
      Module.finrank k ↥(LinearMap.ker X) = Module.finrank k W :=
    LinearMap.finrank_range_add_finrank_ker (X.restrictScalars k)
  have hp : Module.finrank k (W ⧸ P) + Module.finrank k ↥P =
      Module.finrank k W :=
    Submodule.finrank_quotient_add_finrank (P.restrictScalars k)
  have hz : LinearMap.range Z = D.map X := by
    unfold Z
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hz] at hd
  rw [hP] at hw
  omega

private lemma remove_nilpotent_image (a : R) (hn : IsNilpotent a)
    (D A : Submodule R W) (h : D ≤ A ⊔ D.map (mulBy W a)) :
    D ≤ A := by
  have aux : ∀ n : ℕ, (∀ w ∈ D, a ^ n • w ∈ A) → D ≤ A := by
    intro n
    induction n with
    | zero =>
        intro hz w hw
        simpa using hz w hw
    | succ n ih =>
        intro hs
        apply ih
        intro w hw
        obtain ⟨v, hv, z, hz, he⟩ := Submodule.mem_sup.mp (h hw)
        obtain ⟨u, hu, rfl⟩ := hz
        rw [← he, smul_add]
        apply A.add_mem (A.smul_mem _ hv)
        change a ^ n • (a • u) ∈ A
        rw [← mul_smul, ← pow_succ]
        exact hs u hu
  obtain ⟨n, hn⟩ := hn
  apply aux n
  intro w _
  rw [hn, zero_smul]
  exact A.zero_mem

private lemma power_image {x : J} (D : Submodule R W)
    (h : J • D ≤ D.map (mulBy W x.val)) (n : ℕ)
    (w : W) (hw : w ∈ D) (a : R) (ha : a ∈ J ^ n) :
    ∃ v ∈ D, x.val ^ n • v = a • w := by
  induction n generalizing w a with
  | zero =>
      exact ⟨a • w, D.smul_mem a hw, by simp⟩
  | succ n ih =>
      let P : Ideal R :=
        (D.map (mulBy W (x.val ^ (n + 1)))).comap (LinearMap.toSpanSingleton R W w)
      have hp : J ^ (n + 1) ≤ P := by
        rw [pow_succ]
        apply Ideal.mul_le.mpr
        intro b hb c hc
        obtain ⟨v, hv, he⟩ := h (Submodule.smul_mem_smul hc hw)
        change x.val • v = c • w at he
        obtain ⟨z, hz, hz'⟩ := ih v hv b hb
        change (b * c) • w ∈ D.map (mulBy W (x.val ^ (n + 1)))
        refine ⟨z, hz, ?_⟩
        change x.val ^ (n + 1) • z = (b * c) • w
        rw [pow_succ', mul_smul, hz', smul_comm x.val b v, he, mul_smul]
      exact hp ha

end

theorem descent (k : Type*) [Field k] [Algebra k R] [Module k W]
    [IsScalarTower k R W] [FiniteDimensional k W] (x : J)
    (hx : Generates J W x) (hn : IsNilpotent x.val)
    (hq : Module.finrank k (W ⧸ (J • (⊤ : Submodule R W))) + 1 ≤ q) :
    LinearMap.ker (mulBy W (x.val ^ 2)) ≤ denominator J q W ∧
    (J • denominator J q W).comap (mulBy W x.val) ≤ denominator J q W := by
  let X := mulBy W x.val
  let K := denominator J q W ⊔ LinearMap.ker (mulBy W (x.val ^ 2))
  let F : Submodule R W → Submodule R W :=
    fun A => K ⊔ (J • A).comap X
  have hmono : Monotone F := by
    intro A B hab
    have hJ : J • A ≤ J • B := by
      apply Submodule.smul_le.mpr
      intro a ha w hw
      exact Submodule.smul_mem_smul ha (hab hw)
    exact sup_le_sup le_rfl (Submodule.comap_mono hJ)
  let S : ℕ → Submodule R W :=
    Nat.rec (motive := fun _ => Submodule R W) ⊥ (fun _ A => F A)
  have hstep (n : ℕ) : S (n + 1) = F (S n) := rfl
  have hs : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact bot_le
    | succ n ih => exact hmono ih
  obtain ⟨N, _, hN⟩ := chain_plateau k S hs (Module.finrank k W + 1) (by
    intro i
    have hi : Module.finrank k ↥(S i) ≤ Module.finrank k W :=
      (S i).restrictScalars k |>.finrank_le
    omega)
  let D : Submodule R W := S N
  have hfix : F D ≤ D := hN
  have hK : K ≤ D := le_trans le_sup_left hfix
  have hpre : (J • D).comap X ≤ D := le_trans le_sup_right hfix
  have hall (n : ℕ) : S n ≤ D := by
    induction n with
    | zero => exact bot_le
    | succ n ih => exact (hmono ih).trans hfix
  let I : Submodule R W := D.map X
  have hJD : J • D ≤ I := by
    apply Submodule.smul_le.mpr
    intro a ha w hw
    obtain ⟨v, hv⟩ := solve_division hx ⟨a, ha⟩ w
    refine ⟨v, hpre ?_, hv⟩
    change x.val • v ∈ J • D
    rw [hv]
    exact Submodule.smul_mem_smul ha hw
  have hID : I ≤ D := by
    rintro z ⟨w, hw, rfl⟩
    exact D.smul_mem x.val hw
  have hJI : J • I ≤ I.map X := by
    apply Submodule.smul_le.mpr
    intro a ha z hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨a • w, hJD (Submodule.smul_mem_smul ha hw), X.map_smul a w⟩
  have hpush (A : Submodule R W) : F (A ⊔ I) ≤ F A ⊔ I := by
    have hdist : J • (A ⊔ I) ≤ J • A ⊔ I.map X := by
      apply Submodule.smul_le.mpr
      intro a ha w hw
      obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
      rw [smul_add]
      exact Submodule.mem_sup.mpr
        ⟨a • v, Submodule.smul_mem_smul ha hv,
          a • z, hJI (Submodule.smul_mem_smul ha hz), rfl⟩
    apply sup_le
    · exact le_trans (show K ≤ F A from le_sup_left) le_sup_left
    · intro w hw
      have hw' : X w ∈ J • A ⊔ I.map X := hdist hw
      obtain ⟨v, hv, z, hz, he⟩ := Submodule.mem_sup.mp hw'
      obtain ⟨u, hu, rfl⟩ := hz
      have hwu : w - u ∈ (J • A).comap X := by
        change X (w - u) ∈ J • A
        rw [map_sub, ← he, add_sub_cancel_right]
        exact hv
      exact Submodule.mem_sup.mpr
        ⟨w - u, (show (J • A).comap X ≤ F A from le_sup_right) hwu,
          u, hu, sub_add_cancel w u⟩
  let E : ℕ → Submodule R W := fun n => S n ⊔ I
  have hE : Monotone E := by
    intro a b hab
    exact sup_le_sup (hs hab) le_rfl
  have hdim := image_codimension k X D (J • (⊤ : Submodule R W)) hx
  have hE0 : E 0 = I := by
    change (⊥ : Submodule R W) ⊔ I = I
    simp
  obtain ⟨i, hi, hflat⟩ := chain_plateau k E hE q (by
    intro n
    have hED : E n ≤ D := sup_le (hall n) hID
    have hle := Submodule.finrank_mono
      (show (E n).restrictScalars k ≤ D.restrictScalars k from hED)
    have hlt (c : ℕ) :
        c + Module.finrank k (W ⧸ (J • (⊤ : Submodule R W))) < c + q := by
      omega
    rw [hE0]
    exact Nat.lt_of_le_of_lt (Nat.le_trans hle hdim) (hlt _))
  have hclosed : F (E i) ≤ E i := (hpush (S i)).trans hflat
  have hDE : D ≤ E i := by
    have hsub (n : ℕ) : S n ≤ E i := by
      induction n with
      | zero => exact bot_le
      | succ n ih => exact (hmono ih).trans hclosed
    exact hsub N
  have hDS : D ≤ S i :=
    remove_nilpotent_image x.val hn D (S i) hDE
  have hann : ∀ n m : ℕ, m + n + 1 = q → ∀ a : R, a ∈ J ^ m →
      S n ≤ LinearMap.ker (mulBy W (a * x.val ^ (n + 1))) := by
    intro n
    induction n with
    | zero =>
        intro m _ a _
        exact bot_le
    | succ n ih =>
        intro m he a ha
        rw [hstep]
        apply sup_le
        · apply sup_le
          · have ham : a * x.val ^ (n + 1 + 1) ∈ J ^ q := by
              rw [← he, show m + (n + 1) + 1 = m + (n + 1 + 1) by omega,
                pow_add J m (n + 1 + 1)]
              exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow x.property _)
            exact iInf_le (fun b : ↥(J ^ q) => LinearMap.ker (mulBy W b.val))
              ⟨_, ham⟩
          · intro w hw
            change x.val ^ 2 • w = 0 at hw
            change (a * x.val ^ (n + 2)) • w = 0
            rw [pow_add x.val n 2, mul_smul, mul_smul, hw, smul_zero, smul_zero]
        · have haux : J • S n ≤
              LinearMap.ker (mulBy W (a * x.val ^ (n + 1))) := by
            apply Submodule.smul_le.mpr
            intro b hb w hw
            have hab : a * b ∈ J ^ (m + 1) := by
              rw [pow_succ]
              exact Ideal.mul_mem_mul ha hb
            have hz := ih (m + 1) (by omega) (a * b) hab hw
            change ((a * b) * x.val ^ (n + 1)) • w = 0 at hz
            change (a * x.val ^ (n + 1)) • (b • w) = 0
            rw [← mul_smul, show a * x.val ^ (n + 1) * b =
              a * b * x.val ^ (n + 1) by ring]
            exact hz
          intro w hw
          have hz := haux (show X w ∈ J • S n from hw)
          change (a * x.val ^ (n + 1)) • (x.val • w) = 0 at hz
          change (a * x.val ^ (n + 1 + 1)) • w = 0
          rw [pow_succ x.val (n + 1), ← mul_assoc, mul_smul]
          exact hz
  have hzero : D ≤ LinearMap.ker (mulBy W (x.val ^ q)) := by
    have hq' : 1 ≤ q := by omega
    have hz := hann (q - 1) 0 (by omega) 1 (by simp)
    rw [one_mul, Nat.sub_add_cancel hq'] at hz
    exact hDS.trans ((hs (show i ≤ q - 1 by omega)).trans hz)
  have hden : D ≤ denominator J q W := by
    intro w hw
    rw [denominator, Submodule.mem_iInf]
    intro a
    obtain ⟨v, hv, he⟩ := power_image (x := x) D hJD q w hw a.val a.property
    change a.val • w = 0
    rw [← he]
    exact hzero hv
  have hd : denominator J q W ≤ D := le_trans le_sup_left hK
  refine ⟨(le_trans le_sup_right hK).trans hden, ?_⟩
  have he : denominator J q W = D := le_antisymm hd hden
  rw [he]
  exact hpre

theorem division (x : J) (hx : Generates J W x)
    (hker : LinearMap.ker (mulBy W (x.val ^ 2)) ≤ denominator J q W)
    (hstab : (J • denominator J q W).comap (mulBy W x.val) ≤ denominator J q W) :
    ∃ B : J →ₗ[R] Module.End R (T J q W),
      Divides J q W x B ∧
      (∀ C : J →ₗ[R] Module.End R (T J q W), Divides J q W x C → C = B) ∧
      B x = 1 ∧ ∀ s r : J, Commute (B s) (B r) := by
  choose v hv using solve_division hx
  have agree (s : J) (w z : W) (hz : x.val • z = s.val • w) :
      proj J q W (v s w) = proj J q W z := by
    apply proj_eq
    apply hstab
    change x.val • (v s w - z) ∈ J • denominator J q W
    rw [smul_sub, hv, hz, sub_self]
    exact Submodule.zero_mem _
  let A (s : J) : W →ₗ[R] T J q W :=
    { toFun := fun w => proj J q W (v s w)
      map_add' := by
        intro w z
        rw [← map_add]
        apply agree
        rw [smul_add, hv, hv, smul_add]
      map_smul' := by
        intro a w
        change proj J q W (v s (a • w)) = a • proj J q W (v s w)
        rw [← map_smul]
        apply agree
        rw [smul_comm x.val a, hv, smul_comm s.val a] }
  have hz (s : J) : denominator J q W ≤ LinearMap.ker (A s) := by
    intro w hw
    change proj J q W (v s w) = 0
    apply proj_zero
    apply hstab
    change x.val • v s w ∈ J • denominator J q W
    rw [hv]
    exact Submodule.smul_mem_smul s.property hw
  let B₀ (s : J) : Module.End R (T J q W) :=
    (denominator J q W).liftQ (A s) (hz s)
  let B : J →ₗ[R] Module.End R (T J q W) :=
    { toFun := B₀
      map_add' := by
        intro s r
        apply LinearMap.ext
        intro z
        obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
        change proj J q W (v (s + r) w) =
          proj J q W (v s w) + proj J q W (v r w)
        rw [← map_add]
        apply agree
        change x.val • (v s w + v r w) = (s.val + r.val) • w
        rw [smul_add, hv, hv, add_smul]
      map_smul' := by
        intro a s
        apply LinearMap.ext
        intro z
        obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
        change proj J q W (v (a • s) w) = a • proj J q W (v s w)
        rw [← map_smul]
        apply agree
        change x.val • (a • v s w) = (a * s.val) • w
        rw [smul_comm x.val a, hv, mul_smul] }
  have hB : Divides J q W x B := by
    intro s w z he
    exact agree s w z he
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · intro C hC
    apply LinearMap.ext
    intro s
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
    exact (hC s w (v s w) (hv s w)).trans (hB s w (v s w) (hv s w)).symm
  · apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
    exact hB x w w rfl
  · intro s r
    change B s * B r = B r * B s
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
    change B s (B r (proj J q W w)) = B r (B s (proj J q W w))
    rw [hB r w _ (hv r w), hB s w _ (hv s w),
      hB s (v r w) _ (hv s (v r w)), hB r (v s w) _ (hv r (v s w))]
    apply proj_eq
    apply hker
    change x.val ^ 2 • (v s (v r w) - v r (v s w)) = 0
    rw [pow_two, mul_smul, smul_sub, hv, hv, smul_sub,
      smul_comm x.val s.val, smul_comm x.val r.val, hv, hv,
      smul_comm s.val r.val, sub_self]

section

variable {J q W}

private lemma divides_self {x : J} {B : J →ₗ[R] Module.End R (T J q W)}
    (hB : Divides J q W x B) : B x = 1 := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
  exact hB x w w rfl

private lemma compare_division {x y : J}
    (hx : Generates J W x) (hy : Generates J W y)
    {B C : J →ₗ[R] Module.End R (T J q W)}
    (hB : Divides J q W x B) (hC : Divides J q W y C) (s : J) :
    B y * C s = B s := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
  obtain ⟨v, hv⟩ := solve_division hy s w
  obtain ⟨a, ha⟩ := solve_division hx s w
  change B y (C s (proj J q W w)) = B s (proj J q W w)
  rw [hC s w v hv, hB y v a (ha.trans hv.symm), hB s w a ha]

private lemma iterate_division {x : J} (hx : Generates J W x)
    {B : J →ₗ[R] Module.End R (T J q W)}
    (hB : Divides J q W x B) (y : J) (n : ℕ) (w : W) :
    ∃ v : W, (B y ^ n) (proj J q W w) = proj J q W v ∧
      x.val ^ n • v = y.val ^ n • w := by
  induction n with
  | zero =>
      exact ⟨w, by simp, by simp⟩
  | succ n ih =>
      obtain ⟨v, hv, he⟩ := ih
      obtain ⟨z, hz⟩ := solve_division hx y v
      refine ⟨z, ?_, ?_⟩
      · rw [pow_succ']
        change B y ((B y ^ n) (proj J q W w)) = proj J q W z
        rw [hv, hB y v z hz]
      · rw [pow_succ, mul_smul, hz, smul_comm (x.val ^ n) y.val,
          he, ← mul_smul, ← pow_succ']

private lemma unit_val_pow {A : Type*} [Monoid A] (u : Aˣ) (n : ℕ) :
    (↑(u ^ n) : A) = (↑u : A) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact congrArg (fun a : A => a * (↑u : A)) ih

end

theorem change (x y : J) (hx : Generates J W x) (hy : Generates J W y)
    (B C : J →ₗ[R] Module.End R (T J q W))
    (hB : Divides J q W x B) (hC : Divides J q W y C) :
    ∃ u : (Module.End R (T J q W))ˣ,
      ↑u = B y ∧ ↑(u⁻¹) = C x ∧
      (∀ s : J, C s = (↑(u⁻¹) : Module.End R (T J q W)) * B s) ∧
      output J q W y = (output J q W x).comp (B y ^ q) ∧
      ∀ n : ℕ,
        LinearMap.ker (mulBy (T J q W) (y.val ^ n)) =
          LinearMap.ker (mulBy (T J q W) (x.val ^ n)) ∧
        LinearMap.range (mulBy (T J q W) (y.val ^ n)) =
          LinearMap.range (mulBy (T J q W) (x.val ^ n)) := by
  have h₁ : B y * C x = 1 :=
    (compare_division hx hy hB hC x).trans (divides_self hB)
  have h₂ : C x * B y = 1 :=
    (compare_division hy hx hC hB y).trans (divides_self hC)
  let u : (Module.End R (T J q W))ˣ :=
    ⟨B y, C x, h₁, h₂⟩
  refine ⟨u, rfl, rfl, ?_, ?_, ?_⟩
  · intro s
    exact (compare_division hy hx hC hB s).symm
  · apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
    obtain ⟨v, hv, he⟩ := iterate_division hx hB y q w
    rw [LinearMap.comp_apply, hv]
    exact he.symm
  · intro n
    have hact (z : T J q W) :
        x.val ^ n • (B y ^ n) z = y.val ^ n • z := by
      obtain ⟨w, rfl⟩ := proj_surjective (J := J) (q := q) (W := W) z
      obtain ⟨v, hv, he⟩ := iterate_division hx hB y n w
      rw [hv, ← map_smul, he, map_smul]
    let A : Module.End R (T J q W) := ↑((u ^ n)⁻¹)
    have hleft : A * (B y ^ n) = 1 := by
      have he : (↑(u ^ n) : Module.End R (T J q W)) = B y ^ n :=
        unit_val_pow u n
      rw [← he]
      exact (u ^ n).inv_val
    have hright : (B y ^ n) * A = 1 := by
      have he : (↑(u ^ n) : Module.End R (T J q W)) = B y ^ n :=
        unit_val_pow u n
      rw [← he]
      exact (u ^ n).val_inv
    have hl (z : T J q W) : A ((B y ^ n) z) = z :=
      DFunLike.congr_fun hleft z
    have hr (z : T J q W) : (B y ^ n) (A z) = z :=
      DFunLike.congr_fun hright z
    constructor
    · apply Submodule.ext
      intro z
      change y.val ^ n • z = 0 ↔ x.val ^ n • z = 0
      rw [← hact, ← map_smul]
      constructor
      · intro hz
        have he := congrArg A hz
        rw [hl, map_zero] at he
        exact he
      · intro hz
        rw [hz, map_zero]
    · apply Submodule.ext
      intro z
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨(B y ^ n) w, hact w⟩
      · rintro ⟨w, rfl⟩
        refine ⟨A w, ?_⟩
        change y.val ^ n • A w = x.val ^ n • w
        rw [← hact, hr]

variable {k : Type*} [Field k]

variable (V : Type*) [AddCommGroup V] [Module R V] (t : ℕ)

local notation "Lₜ" => (J ^ t • (⊤ : Submodule R V))
local notation "Qₜ" => T J q ↥Lₜ

private lemma input_change (x y : J) (B : J →ₗ[R] Module.End R Qₜ)
    (hB : Divides J q ↥Lₜ x B) :
    input J q V t y = (input J q V t x).map (B y ^ t) := by
  let w (a b : ℕ) (e : a + b = t) (v : V) : ↥Lₜ :=
    ⟨(y.val ^ a * x.val ^ b) • v, by
      apply Submodule.smul_mem_smul
      · rw [← e, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow y.property a)
          (Ideal.pow_mem_pow x.property b)
      · simp⟩
  let p : V → ↥Lₜ := w 0 t (zero_add t)
  let r : V → ↥Lₜ := w t 0 (add_zero t)
  have hp (v : V) : (p v).val = x.val ^ t • v := by
    change (y.val ^ 0 * x.val ^ t) • v = _
    simp
  have hr (v : V) : (r v).val = y.val ^ t • v := by
    change (y.val ^ t * x.val ^ 0) • v = _
    simp
  have hiter (a b : ℕ) (e : a + b = t) (v : V) :
      (B y ^ a) (proj J q ↥Lₜ (p v)) = proj J q ↥Lₜ (w a b e v) := by
    induction a generalizing b with
    | zero =>
        have hb : b = t := by omega
        subst b
        rw [pow_zero]
        rfl
    | succ a ih =>
        have e' : a + (b + 1) = t := by omega
        rw [pow_succ']
        change B y ((B y ^ a) (proj J q ↥Lₜ (p v))) = _
        rw [ih (b + 1) e']
        apply hB
        apply Subtype.ext
        change x.val • ((y.val ^ (a + 1) * x.val ^ b) • v) =
          y.val • ((y.val ^ a * x.val ^ (b + 1)) • v)
        rw [← mul_smul, ← mul_smul]
        congr 1
        ring
  have hmem (s : J) (f : V → ↥Lₜ)
      (hf : ∀ v, (f v).val = s.val ^ t • v) (z : Qₜ) :
      z ∈ input J q V t s ↔ ∃ v : V, proj J q ↥Lₜ (f v) = z := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      change a.val ∈ LinearMap.range (mulBy V (s.val ^ t)) at ha
      obtain ⟨v, hv⟩ := ha
      have he : f v = a := Subtype.ext ((hf v).trans hv)
      exact ⟨v, congrArg (proj J q ↥Lₜ) he⟩
    · rintro ⟨v, rfl⟩
      refine ⟨f v, ?_, rfl⟩
      change (f v).val ∈ LinearMap.range (mulBy V (s.val ^ t))
      exact ⟨v, (hf v).symm⟩
  apply Submodule.ext
  intro z
  rw [hmem y r hr]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨proj J q ↥Lₜ (p v), (hmem x p hp _).mpr ⟨v, rfl⟩,
      hiter t 0 (add_zero t) v⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨v, rfl⟩ := (hmem x p hp a).mp ha
    exact ⟨v, (hiter t 0 (add_zero t) v).symm⟩

private lemma unit_shift {A : Type*} [Monoid A] (u : Aˣ) (b c : A)
    (hb : Commute (↑u : A) b) (hc : c = (↑(u⁻¹) : A) * b) (n : ℤ) :
    c * (↑(u ^ n) : A) = (↑(u ^ (n - 1)) : A) * b ∧
    (↑(u ^ n) : A) * c = b * (↑(u ^ (n - 1)) : A) := by
  have hi : Commute (↑(u⁻¹) : A) b := by
    change (↑(u⁻¹) : A) * b = b * (↑(u⁻¹) : A)
    calc
      (↑(u⁻¹) : A) * b =
          ((↑(u⁻¹) : A) * b) * ((↑u : A) * (↑(u⁻¹) : A)) := by
            rw [show (↑u : A) * (↑(u⁻¹) : A) = 1 from u.val_inv, mul_one]
      _ = (↑(u⁻¹) : A) * (b * (↑u : A)) * (↑(u⁻¹) : A) := by
            simp only [mul_assoc]
      _ = b * (↑(u⁻¹) : A) := by
            rw [← hb.eq, ← mul_assoc,
              show (↑(u⁻¹) : A) * (↑u : A) = 1 from u.inv_val, one_mul]
  have hp (m : ℤ) : Commute (↑(u ^ m) : A) b := by
    cases m with
    | ofNat m =>
        change Commute (↑(u ^ (m : ℤ)) : A) b
        rw [zpow_natCast, unit_val_pow]
        exact hb.pow_left m
    | negSucc m =>
        change Commute (↑(u ^ (-((m + 1 : ℕ) : ℤ))) : A) b
        rw [zpow_neg, zpow_natCast, ← inv_pow, unit_val_pow]
        exact hi.pow_left (m + 1)
  constructor
  · rw [hc, mul_assoc, ← (hp n).eq, ← mul_assoc,
      show n - 1 = -1 + n by omega, zpow_add, zpow_neg_one]
    <;> rfl
  · rw [hc, ← mul_assoc, ← (hp (n - 1)).eq, sub_eq_add_neg,
      zpow_add, zpow_neg_one]
    <;> rfl

private lemma word_product_shift {M ι : Type*} [AddCommGroup M] [Module k M]
    (A C : ι → Module.End k M) (D : ℤ → Module.End k M)
    (h : ∀ s n, C s * D n = D (n - 1) * A s)
    (m : ℤ) (i : ℕ) (a : Fin i → ι) :
    (List.ofFn (fun j => C (a j))).prod * D m =
      D (m - i) * (List.ofFn (fun j => A (a j))).prod := by
  induction i with
  | zero => simp
  | succ i ih =>
      simp only [List.ofFn_succ, List.prod_cons]
      rw [mul_assoc, ih (fun j => a j.succ), ← mul_assoc, h, mul_assoc]
      rw [show m - (i : ℤ) - 1 = m - ((i + 1 : ℕ) : ℤ) by omega]

private lemma transport_words {M ι : Type*} [AddCommGroup M] [Module k M]
    (A C : ι → Module.End k M) (D : ℤ → Module.End k M)
    (S S' : Submodule k M) (m i : ℕ)
    (hs : S' = S.map (D m))
    (h : ∀ s n, C s * D n = D (n - 1) * A s) :
    words C S' i = (words A S i).map (D ((m : ℤ) - i)) := by
  rw [hs]
  unfold words
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro a
  have hmap (f g : Module.End k M) :
      (S.map f).map g = S.map (g * f) := by
    apply Submodule.ext
    intro z
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  rw [hmap, hmap, word_product_shift A C D h (m : ℤ) i a]

theorem change_words [Algebra k R] [Module k V] [IsScalarTower k R V]
    (x y : J) (hx : Generates J ↥Lₜ x) (hy : Generates J ↥Lₜ y)
    (B C : J →ₗ[R] Module.End R Qₜ)
    (hB : Divides J q ↥Lₜ x B) (hC : Divides J q ↥Lₜ y C)
    (hc : ∀ s : J, Commute (B y) (B s))
    (u : (Module.End R Qₜ)ˣ) (hu : ↑u = B y) (i : ℕ) :
    words (fun s : J => (C s).restrictScalars k) ((input J q V t y).restrictScalars k) i =
      (words (fun s : J => (B s).restrictScalars k) ((input J q V t x).restrictScalars k) i).map
        ((↑(u ^ ((t : ℤ) - i)) : Module.End R Qₜ).restrictScalars k) ∧
    words (fun s : J => ((C s).restrictScalars k).dualMap)
        (LinearMap.range ((output J q ↥Lₜ y).restrictScalars k).dualMap) i =
      (words (fun s : J => ((B s).restrictScalars k).dualMap)
        (LinearMap.range ((output J q ↥Lₜ x).restrictScalars k).dualMap) i).map
          ((↑(u ^ ((q : ℤ) - i)) : Module.End R Qₜ).restrictScalars k).dualMap := by
  obtain ⟨u', hu', _, hC', hout, _⟩ :=
    RankCriteria.Division.change J q ↥Lₜ x y hx hy B C hB hC
  have he : u = u' := Units.ext (hu.trans hu'.symm)
  subst u'
  have hcomm (s : J) : Commute (↑u : Module.End R Qₜ) (B s) := by
    rw [hu]
    exact hc s
  have hshift (s : J) (n : ℤ) :=
    unit_shift u (B s) (C s) (hcomm s) (hC' s) n
  constructor
  · refine transport_words
      (fun s : J => (B s).restrictScalars k)
      (fun s : J => (C s).restrictScalars k)
      (fun n : ℤ => (↑(u ^ n) : Module.End R Qₜ).restrictScalars k)
      ((input J q V t x).restrictScalars k)
      ((input J q V t y).restrictScalars k) t i ?_ ?_
    · rw [input_change J q V t x y B hB, zpow_natCast, unit_val_pow, hu]
      rfl
    · intro s n
      exact congrArg (fun f : Module.End R Qₜ => f.restrictScalars k)
        (hshift s n).1
  · refine transport_words
      (fun s : J => ((B s).restrictScalars k).dualMap)
      (fun s : J => ((C s).restrictScalars k).dualMap)
      (fun n : ℤ => ((↑(u ^ n) : Module.End R Qₜ).restrictScalars k).dualMap)
      (LinearMap.range ((output J q ↥Lₜ x).restrictScalars k).dualMap)
      (LinearMap.range ((output J q ↥Lₜ y).restrictScalars k).dualMap)
      q i ?_ ?_
    · have hd : ((output J q ↥Lₜ y).restrictScalars k).dualMap =
          ((↑(u ^ (q : ℤ)) : Module.End R Qₜ).restrictScalars k).dualMap.comp
            ((output J q ↥Lₜ x).restrictScalars k).dualMap := by
        rw [hout, zpow_natCast, unit_val_pow, hu]
        rfl
      rw [hd, LinearMap.range_comp]
    · intro s n
      exact congrArg (fun f : Module.End R Qₜ => (f.restrictScalars k).dualMap)
        (hshift s n).2

end RankCriteria.Division
end
end
