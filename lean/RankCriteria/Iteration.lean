-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.Compress
public import RankCriteria.FullSpectrum
public import RankCriteria.Orbit
public import RankCriteria.Orthogonal

@[expose] public section
noncomputable section

namespace RankCriteria.Iteration

open Module

open RankCriteria.Compress

universe v
variable {k D : Type*} [Field k] {n : ℕ}

variable {T : Type v} [AddCommGroup T] [Module k T]

variable [FiniteDimensional k T]

omit [FiniteDimensional k T] in
private theorem compress_relation (U : Submodule k T) (r : T →ₗ[k] U)
    (hr : r.comp U.subtype = LinearMap.id)
    (x z A B : End k T) (c : k)
    (hx : Commute (U.subtype.comp r) x) (hz : Commute (U.subtype.comp r) z)
    (h : x * B - B * x - (z * A - A * z) = c • (1 : End k T)) :
    compress U r x * compress U r B - compress U r B * compress U r x -
      (compress U r z * compress U r A - compress U r A * compress U r z) =
        c • (1 : End k U) := by
  have he := congrArg (compress U r) h
  simpa only [map_sub, map_smul, compress_one U r hr,
    (compress_mul U r hr x B hx).1, (compress_mul U r hr x B hx).2,
    (compress_mul U r hr z A hz).1, (compress_mul U r hr z A hz).2] using he

variable [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]

private theorem iterate (η : D → D → k) (n : ℕ) (d : ℕ) :
    ∀ (T : Type v) [AddCommGroup T] [Module k T] [FiniteDimensional k T]
      (X Y : D → End k T) (u w : Fin n → D),
      (∀ a b, Commute (X a) (X b)) →
      (∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T)) →
      Planes η u w → (∀ i, X (u i) * X (w i) = 0) →
      (d = 1 ∨ (d = p ∧ Extra X η u w)) → p ^ n * d ∣ finrank k T := by
  induction n generalizing D with
  | zero =>
    intro V _ _ _ X Y u w _ _ _ _ hd
    rw [pow_zero, one_mul]
    rcases hd with rfl | ⟨rfl, a, b, A, B, c, hc, _, hm⟩
    · apply one_dvd
    · exact Orthogonal.detected_dvd _ (X a) (X b) A B c hc hm
  | succ n ih =>
    intro V _ _ _ X Y u w comm mixed planes hzero hd
    let P := X (u 0) * Y (w 0) + Y (u 0) * X (w 0)
    have zeroRev : X (w 0) * X (u 0) = 0 := (comm _ _).eq.trans (hzero 0)
    have heq : X (u 0) * Y (w 0) - Y (w 0) * X (u 0) -
        (X (w 0) * Y (u 0) - Y (u 0) * X (w 0)) = 1 := by
      rw [mixed, planes.1, one_smul]
    have hcomm (a : D) (hu : η (u 0) a = 0) (hw : η (w 0) a = 0) :
        Commute P (X a) := by
      apply Orthogonal.commute_spectral _ _ _ _ _ (Y a) (hzero 0) (comm _ _) (comm _ _)
      · exact sub_eq_zero.mp (by rw [mixed, hu, zero_smul])
      · exact sub_eq_zero.mp (by rw [mixed, hw, zero_smul])
    rw [pow_succ', mul_assoc]
    apply (Orbit.multiplicities p (p ^ n * d) P
      (FullSpectrum.fullSpectrum (p := p) _ _ _ _ (hzero 0) zeroRev heq) ?_).1
    intro a
    let U := P.maxGenEigenspace a
    obtain ⟨r, hr, hproj⟩ := projection P a
    let D' := {b : D // η (u 0) b = 0 ∧ η (w 0) b = 0}
    let u' : Fin n → D' := fun i =>
      ⟨u i.succ, (planes.2 0 i.succ (Fin.succ_ne_zero i).symm).1,
        (planes.2 0 i.succ (Fin.succ_ne_zero i).symm).2.2.1⟩
    let w' : Fin n → D' := fun i =>
      ⟨w i.succ, (planes.2 0 i.succ (Fin.succ_ne_zero i).symm).2.1,
        (planes.2 0 i.succ (Fin.succ_ne_zero i).symm).2.2.2⟩
    have hpres (b : D') : Commute (U.subtype.comp r) (X b.val) :=
      hproj _ (hcomm _ b.property.1 b.property.2)
    apply ih (fun b c : D' => η b.val c.val) U (fun b => compress U r (X b.val))
      (fun b => compress U r (Y b.val)) u' w'
    · intro b c
      exact ((compress_mul U r hr _ _ (hpres b)).1.symm.trans
        ((congrArg (compress U r) (comm b.val c.val).eq).trans (compress_mul U r hr _ _ (hpres c)).1))
    · intro b c
      exact compress_relation U r hr _ _ _ _ _ (hpres b) (hpres c) (mixed _ _)
    · exact ⟨fun i => planes.1 i.succ, fun i j hij =>
        planes.2 i.succ j.succ (fun h => hij (Fin.succ_injective _ h))⟩
    · intro i
      rw [← (compress_mul U r hr _ _ (hpres (u' i))).1]
      exact (congrArg (compress U r) (hzero i.succ)).trans (map_zero _)
    · rcases hd with hon | ⟨hdp, b, c, B, C, s, hs, ho, hrel⟩
      · exact Or.inl hon
      let b' : D' := ⟨b, (ho 0).1, (ho 0).2.1⟩
      let c' : D' := ⟨c, (ho 0).2.2⟩
      exact Or.inr ⟨hdp, b', c', compress U r B, compress U r C, s, hs,
        fun i => ho i.succ, compress_relation U r hr _ _ _ _ _ (hpres b') (hpres c') hrel⟩

/-- Divisibility from orthogonal pairs with zero products, and the additional
factor from a detected pair in the common orthogonal complement. -/
theorem pairs (X Y : D → End k T) (η : D → D → k) (u w : Fin n → D)
    (hc : ∀ a b, Commute (X a) (X b))
    (hm : ∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (hpairs : Planes η u w) (hz : ∀ i, X (u i) * X (w i) = 0) :
    p ^ n ∣ finrank k T ∧ (Extra X η u w → p ^ (n + 1) ∣ finrank k T) := by
  constructor
  · simpa using iterate p η n 1 T X Y u w hc hm hpairs hz (Or.inl rfl)
  · intro extra
    rw [pow_succ]
    exact iterate p η n p T X Y u w hc hm hpairs hz (Or.inr ⟨rfl, extra⟩)

end RankCriteria.Iteration

end
