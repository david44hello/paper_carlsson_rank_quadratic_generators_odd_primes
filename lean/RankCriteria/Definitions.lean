-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankCriteria.BlockSplit
open Module
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
def Single (Y : End k T) (L : Submodule k T) : Prop :=
  ∃ (i : ℕ) (v : T), (Y ^ i) v ≠ 0 ∧ (Y ^ (i + 1)) v = 0 ∧
    L = Submodule.span k (Set.range fun j : Fin (i+1) => (Y ^ (j : ℕ)) v)
end RankCriteria.BlockSplit

namespace RankCriteria.TripleBridge
open Module
variable {k L T : Type*} [Field k] [AddCommGroup L] [Module k L]
    [AddCommGroup T] [Module k T]
def induced (x : End k T) (X : L →ₗ[k] End k T)
    (hl : ∀ v, x * X v = 0) (hr : ∀ v, X v * x = 0) :
    L →ₗ[k] (T ⧸ LinearMap.range x) →ₗ[k] LinearMap.ker x where
  toFun v := (LinearMap.range x).liftQ
    ((X v).codRestrict (LinearMap.ker x)
      (fun t => DFunLike.congr_fun (hl v) t))
    (by rintro _ ⟨t, rfl⟩; apply LinearMap.mem_ker.mpr; exact Subtype.ext (DFunLike.congr_fun (hr v) t))
  map_add' v w := by
    ext z
    change X (v + w) z = X v z + X w z
    rw [map_add, LinearMap.add_apply]
  map_smul' c v := by
    ext z
    change X (c • v) z = c • X v z
    rw [map_smul, LinearMap.smul_apply]
end RankCriteria.TripleBridge

namespace RankCriteria.Radical
open Module
variable {k D T : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]
def annihilator (X : D →ₗ[k] End k T) : Submodule k D where
  carrier := {a | ∀ b, X a * X b = 0}
  add_mem' := by
    intro a b ha hb c
    rw [map_add, add_mul, ha c, hb c, zero_add]
  zero_mem' := by intro b; rw [map_zero, zero_mul]
  smul_mem' := by intro c a ha b; rw [map_smul, smul_mul_assoc, ha b, smul_zero]
end RankCriteria.Radical

namespace RankCriteria.ZeroProducts
open Module
variable {k T D : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    (p : ℕ) [Fact p.Prime] [CharP k p]
def contractions (X : D →ₗ[k] End k T) (A : Submodule k (D →ₗ[k] D →ₗ[k] k)) :
    A →ₗ[k] Radical.annihilator X →ₗ[k] Dual k D where
  toFun η := η.val.flip.comp (Radical.annihilator X).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def support (X : D →ₗ[k] End k T) (A : Submodule k (D →ₗ[k] D →ₗ[k] k)) :=
  Submodule.span k (Set.range (fun pair : A × Radical.annihilator X =>
    contractions X A pair.1 pair.2))
end RankCriteria.ZeroProducts

namespace RankCriteria.Words
open Module
variable {k D T : Type*} [Field k] [AddCommGroup T] [Module k T]
def generated (X : D → End k T) : Submodule k (End k T) :=
  Submodule.span k {a | ∃ l : List D, 0 < l.length ∧ (l.map X).prod = a}
end RankCriteria.Words

namespace RankCriteria.Division
variable {R : Type*} [CommRing R] (J : Ideal R) (q : ℕ)
variable (W : Type*) [AddCommGroup W] [Module R W]
def mulBy (a : R) : Module.End R W := a • (1 : Module.End R W)
def denominator : Submodule R W :=
  ⨅ a : ↥(J ^ q), LinearMap.ker (mulBy W a.val)
abbrev T := W ⧸ denominator J q W
def proj : W →ₗ[R] T J q W := (denominator J q W).mkQ
def output (x : J) : T J q W →ₗ[R] W :=
  (denominator J q W).liftQ (mulBy W (x.val ^ q))
    (iInf_le (fun a : ↥(J ^ q) => LinearMap.ker (mulBy W a.val))
      ⟨x.val ^ q, Ideal.pow_mem_pow x.property q⟩)
def Generates (x : J) : Prop :=
  LinearMap.range (mulBy W x.val) = J • (⊤ : Submodule R W)
def Divides (x : J) (B : J →ₗ[R] Module.End R (T J q W)) : Prop :=
  ∀ (s : J) (w v : W), x.val • v = s.val • w →
    B s (proj J q W w) = proj J q W v
variable {k : Type*} [Field k]
def words {M ι : Type*} [AddCommGroup M] [Module k M]
    (A : ι → Module.End k M) (S : Submodule k M) (i : ℕ) : Submodule k M :=
  ⨆ a : Fin i → ι, S.map (List.ofFn (fun j => A (a j))).prod
variable (V : Type*) [AddCommGroup V] [Module R V] (t : ℕ)
local notation "Lₜ" => (J ^ t • (⊤ : Submodule R V))
local notation "Qₜ" => T J q ↥Lₜ
def input (x : J) : Submodule R Qₜ :=
  ((LinearMap.range (mulBy V (x.val ^ t))).comap (Lₜ).subtype).map (proj J q ↥Lₜ)
end RankCriteria.Division

namespace RankCriteria.QuotientSpectrum
open Module
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
def fromQuotient (x z : End k T) (hxz : x * z = 0) (hzx : z * x = 0) :
    (T ⧸ LinearMap.range x) →ₗ[k] LinearMap.ker x :=
  (LinearMap.range x).liftQ (z.codRestrict (LinearMap.ker x)
    (fun t => DFunLike.congr_fun hxz t))
    (by rintro _ ⟨t,rfl⟩; exact Subtype.ext (DFunLike.congr_fun hzx t))
def toQuotient (x Y : End k T) : LinearMap.ker x →ₗ[k] (T ⧸ LinearMap.range x) :=
  (LinearMap.range x).mkQ.comp (Y.comp (LinearMap.ker x).subtype)
def inside (x K : End k T) : End k (LinearMap.range x) :=
  (x * K).restrict (fun t _ => ⟨K t, rfl⟩)
end RankCriteria.QuotientSpectrum

namespace RankCriteria.Evaluation
open Module
variable {k D T : Type*} [Field k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
def productMap (X : D →ₗ[k] End k T) : D →ₗ[k] D →ₗ[k] End k T where
  toFun a := (LinearMap.mul k (End k T) (X a)).comp X
  map_add' a b := by ext w; simp [add_mul]
  map_smul' c a := by ext w; simp
def componentsAt (X : D →ₗ[k] End k T) (u : D) : Submodule k (Dual k D) :=
  LinearMap.range ((productMap X u).dualMap)
def evalForms (u : D) : (D →ₗ[k] D →ₗ[k] k) →ₗ[k] Dual k D where
  toFun f := f u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end RankCriteria.Evaluation

namespace RankCriteria.PairCount
variable {α : Type*} [DecidableEq α]
def weight (w : α → ℕ) (A : Finset α) : ℕ :=
  ∑ a ∈ A, w a
def layer (F : Finset (Finset α)) (s : ℕ) : Finset (Finset α) :=
  F.filter fun A => A.card = s
def Gaps (W : Finset ℕ) (D : ℕ) : Prop :=
  ∀ b ∈ W, (∃ a ∈ W, a < b) → ∃ a ∈ W, a < b ∧ b ≤ a + D
def fresh (R : Finset ℕ) (S : ℕ → Finset α) (r : ℕ) : Finset α :=
  S r \ ((R.filter fun q => q < r).biUnion S)
def lastGroup (R : Finset ℕ) (S : ℕ → Finset α) (r : ℕ) : ℕ :=
  (R.filter fun q => S r ∩ fresh R S q ≠ ∅).sup id
def groupRank (R : Finset ℕ) (S : ℕ → Finset α) (r : ℕ) : ℕ :=
  (R.filter fun q => q ≤ r ∧ lastGroup R S q = lastGroup R S r).card
def charge (R : Finset ℕ) (S : ℕ → Finset α) (r : ℕ) : ℚ :=
  if fresh R S r ≠ ∅ then
    1 - (1 / 2 : ℚ) ^ (fresh R S r).card
  else
    (1 / 2 : ℚ) ^ min (groupRank R S r) (S r \ S 0).card
end RankCriteria.PairCount

namespace RankCriteria.Weight
variable {m n : ℕ}
abbrev Monomial (m n : ℕ) := Finset (Fin m) × (Fin n → ℕ)
def u (P a : ℕ) : ℕ :=
  ⌊(P : ℝ) * Real.logb 2 ((a : ℝ) + 1) / (a : ℝ)⌋₊
def u₀ (P a : ℕ) : ℕ :=
  if h : (Finset.Icc 1 a).Nonempty then
    (Finset.Icc 1 a).inf' h (fun j => P * Nat.log 2 (j + 1) / j)
  else 0
def divisors (x : Monomial m n) : Finset (Monomial m n) :=
  x.1.powerset.product
    (Fintype.piFinset (fun i : Fin n => Finset.range (x.2 i + 1)))
def cost (P : ℕ) (a : Fin n → ℕ) (x : Monomial m n) : ℕ :=
  x.1.card * P + ∑ i, x.2 i * u P (a i)
end RankCriteria.Weight

namespace RankCriteria.CupData
open Module
open Weight
variable {m n : ℕ}
def joinWord (x y : Monomial m n) : Monomial m n :=
  (x.1 ∪ y.1, x.2 + y.2)
def pureEven (m : ℕ) (i : Fin n) (d : ℕ) : Monomial m n :=
  (∅, Pi.single i d)
def keep (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (v : Monomial m n → V) (c : Monomial m n → ℕ) (x : Monomial m n) : Prop :=
  v x ∉ Submodule.span k {z | ∃ y, c y < c x ∧ z = v y}
end RankCriteria.CupData

namespace RankCriteria.WordChange
open Module
open Division
variable {R k V : Type*} [CommRing R] [Field k] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V] [FiniteDimensional k V]
abbrev layer (J : Ideal R) (V : Type*) [AddCommGroup V] [Module R V] (t : ℕ) :=
  ↥(J ^ t • (⊤ : Submodule R V))
end RankCriteria.WordChange

namespace RankCriteria.CupTable
open Module
open CupData Weight
variable {k V : Type*} [Field k] [Ring V] [Algebra k V]
    {m n : ℕ}
def crossings (A B : Finset (Fin m)) : ℕ :=
  ((A ×ˢ B).filter fun p => p.2 < p.1).card
end RankCriteria.CupTable

namespace RankCriteria.GrowthBudget
open Module
open Finset
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]
def size (bin : ι → ℕ) (j : ℕ) : ℕ :=
  (univ.filter fun b => bin b = j).card
end RankCriteria.GrowthBudget

namespace RankCriteria.LogAction
open Module
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
def diff (g : (End k T)ˣ) (H : End k T) : End k T :=
  g.val * H * g.inv - H
def insert (x H : End k T) : ℕ → End k T
  | 0 => 0
  | n+1 => H * x^n + x * insert x H n
def coefficient (k : Type*) [Field k] (n : ℕ) : k :=
  (-1 : k)^n / ((n + 1 : ℕ) : k)
def logOp (p : ℕ) (g : (End k T)ˣ) : End k T :=
  ∑ n ∈ Finset.range (p-1), coefficient k n • (g.val - 1)^(n+1)
def transport (p : ℕ) (g : (End k T)ˣ) (H : End k T) : End k T :=
  ∑ n ∈ Finset.range (p-1), coefficient k n • insert (g.val - 1) (H * g.val) (n+1)
end RankCriteria.LogAction

namespace RankCriteria.LogSum
open Module
open RankCriteria.LogAction
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
variable {ι : Type*} [Fintype ι]
def family (p : ℕ) (g : ι → (End k T)ˣ) (a : ι → k) : End k T :=
  ∑ i, a i • logOp p (g i)
end RankCriteria.LogSum

namespace RankCriteria.LogSection
open Module
open LogAction
variable {k T ι : Type*} [Field k] [AddCommGroup T] [Module k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]
variable [Fintype ι] [DecidableEq ι]
def sectionMap (g : ι → (End k T)ˣ) : (ι → k) →ₗ[k] End k T where
  toFun := LogSum.family p g
  map_add' a b := by simp [LogSum.family, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [LogSum.family, Finset.smul_sum, mul_smul]
end RankCriteria.LogSection

namespace RankCriteria.Complement
open Module
open Evaluation
variable {k D T : Type*} [Field k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
def undetected (A : Submodule k (D →ₗ[k] D →ₗ[k] k)) (u : D) : Submodule k D :=
  ⨅ η : A, LinearMap.ker (η.val u)
end RankCriteria.Complement

namespace RankCriteria.Projection
variable {r n : ℕ}
def blockSize (σ : Fin r → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun a => σ a = i).card
def triangularBound (σ : Fin r → Fin n) : ℕ :=
  Nat.choose (r + 1) 2 + ∑ i : Fin n, Nat.choose (blockSize σ i) 2
variable (K : Type*) [Field K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
def commonOutput (x : Fin r → Fin r → V) : Submodule K V :=
  Submodule.span K (Set.range fun p : Fin r × Fin r => x p.1 p.2)
end RankCriteria.Projection

namespace RankCriteria.ExteriorRows
open Module
variable {k G I : Type*} [Field k] [AddCommGroup G] [Module k G] {r n : ℕ}
def level (σ : Fin r → Fin n) : Fin r ⊕ I → ℕ
  | .inl b => (σ b).val
  | .inr _ => n
def prior (k : Type*) [Field k] [Module k G]
    (σ : Fin r → Fin n) (F : Fin n → (Fin r ⊕ I) → G) (i : Fin n) : Submodule k G :=
  Submodule.span k {z | ∃ b, σ b < i ∧ z = F (σ b) (.inl b)}
def boundary {A : Type*} (E : List A → G →ₗ[k] k) (f : A → G) (pre : List A) :
    List A → k
  | [] => 0
  | x :: xs => E (pre ++ xs) (f x) - boundary E f (pre ++ [x]) xs
end RankCriteria.ExteriorRows

namespace RankCriteria.Lowering
open Module
open ExteriorRows Projection
variable {k G I : Type*} [Field k] [AddCommGroup G] [Module k G] {r n : ℕ}
variable {Γ : Type*}
def position : Fin r ⊕ I → ℕ
  | .inl a => a.val
  | .inr _ => r
def output (σ : Fin r → Fin n) (F : Fin n → (Fin r ⊕ I) → G)
    (E : Γ → List (Fin r ⊕ I) → G →ₗ[k] k)
    (a b : Fin r) (γ : Γ) (l : List (Fin r ⊕ I)) : k := by
  classical
  exact if ∀ i ∈ l, a.val < position i then E γ (.inl a :: l) (F (σ b) (.inl b)) else 0
def firstOrder (σ : Fin r → Fin n) (F : Fin n → (Fin r ⊕ I) → G)
    (E : List (Fin r ⊕ I) → G →ₗ[k] k)
    (a b : Fin r) : (I → k) × (Fin r → k) :=
  (fun i => E [.inl a,.inr i] (F (σ b) (.inl b)),
   fun j => if a < j then E [.inl a, .inl j] (F (σ b) (.inl b)) else 0)
end RankCriteria.Lowering

namespace RankCriteria.WordLevel
open Module
variable {k T L : Type*} [Field k] [CommRing T] [Algebra k T]
    [AddCommGroup L] [Module k L]
def level (x : T) (B : L →ₗ[k] T) (n : ℕ) : Submodule k T :=
  Submodule.span k {z | ∃ (l : List L) (a : ℕ), l.length ≤ n ∧ z = x^a * (l.map B).prod}
end RankCriteria.WordLevel

namespace RankCriteria.ActiveRanks
open Module
open Finset
variable {k L ι : Type*} [Field k] [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [Fintype ι]
def space (χ : ι → Dual k L) (s : Finset ι) : Submodule k (Dual k L) :=
  Submodule.span k (χ '' (s : Set ι))
def group (s : Finset ι) (bin : ι → ℕ) (j : ℕ) : Finset ι :=
  s.filter fun b => bin b = j
end RankCriteria.ActiveRanks

namespace RankCriteria.Grouped
open Module
open Finset ActiveRanks
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]
variable [Infinite k] {M L : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
def shift (f : T →ₗ[k] W) (x : T) (i : ℕ) : T →ₗ[k] W :=
  f.comp (Algebra.lmul k T (x^(2^i)))
def active (e : ι → T) (f : T →ₗ[k] W) (x : T) : ℕ → Finset ι
  | 0 => univ
  | i+1 => by
    classical
    exact univ.filter fun b => ∃ u, f (x^(2^i+2^i)*(e b*u)) ≠ 0
end RankCriteria.Grouped

namespace RankCriteria.IncidenceWord
open Module
open Finset
variable {h P s : ℕ}
def degree (t : Fin h → Fin P → Finset (Fin s)) (i : Fin s) : ℕ :=
  ∑ a, (univ.filter fun b => i ∈ t a b).card
def linear (t : Fin h → Fin P → Finset (Fin s)) (i : Fin s) (a : Fin h) : ℕ :=
  (univ.filter fun b => t a b = {i}).card
end RankCriteria.IncidenceWord

namespace RankCriteria.NormIncidence
open Module
open Finset ActiveRanks
variable {k T W ι : Type*} [Field k] [CommRing T] [Algebra k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [Fintype ι]
variable [Infinite k] {M L : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
open Grouped IncidenceWord
def outside (H : Submodule k L) (v : Basis (Fin (finrank k L)) k L) : Finset (Fin (finrank k L)) := by
  classical
  exact univ.filter fun i => v i ∉ H
end RankCriteria.NormIncidence

namespace RankCriteria.CyclicData
open Module
variable {k X A ι : Type*} [Field k] [Fintype ι]
abbrev Rows (k ι A X : Type*) := (ι → ℕ) → A → X → k
def expense (p j : ℕ) : ℕ := p*(j/2) + j%2
def supported (p : ℕ) (w : A → ι → ℕ) (H : X → ι → ℕ) (n : ℕ) (F : Rows k ι A X) : Prop :=
  ∀ α b x, F α b x ≠ 0 → (∑ i, α i) = n ∧ ∀ i, expense p (α i) + w b i ≤ H x i
def phase (ζ : k) (n : ℕ) := ζ^((n+1)/2)
def atPure (pureRow : A → X) (F : Rows k ι A X) : Prop :=
  ∀ α b a, F α b (pureRow a) = 0
def double (w : A → ι → ℕ) (a : A) : ι → ℕ := fun i => 2 * w a i
end RankCriteria.CyclicData

namespace RankCriteria.CyclicStage
open Module
open CyclicData
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [Fintype X]
def act (d : End k (X → k)) : End k (Rows k ι A X) :=
  { toFun := fun F α b => d (F α b)
    map_add' := by
      intro F G
      funext α b
      exact map_add d _ _
    map_smul' := by
      intro c F
      funext α b
      exact map_smul d _ _ }
def allowed (k : Type*) [Field k] (H : X → ι → ℕ) (P : (ι → ℕ) → Prop) :
    Submodule k (X → k) where
  carrier := {f | ∀ x, f x ≠ 0 → P (H x)}
  zero_mem' := by
    intro x hx
    exact (hx rfl).elim
  add_mem' := by
    intro f g hf hg x hx
    by_cases h : P (H x)
    · exact h
    · have h1 := not_ne_iff.mp (mt (hf x) h)
      have h2 := not_ne_iff.mp (mt (hg x) h)
      exact (hx (by simp [h1,h2])).elim
  smul_mem' := by
    intro c f hf x hx
    apply hf x
    intro h
    exact hx (by simp [h])
end RankCriteria.CyclicStage

namespace RankCriteria.KoszulRows
open Module
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]
def down (α : ι → ℕ) (i : ι) (j : ι) : ℕ :=
  if j = i then α j - 1 else α j
def sign (k : Type*) [Field k] (α : ι → ℕ) (i : ι) : k :=
  (-1 : k) ^ ∑ j ∈ Finset.univ.filter (fun j => j < i), α j
def jump (p a : ℕ) : ℕ := if Even a then p-1 else 1
def term (p : ℕ) (L : ι → End k V) (i : ι) (F : (ι → ℕ) → V) (α : ι → ℕ) : V :=
  if 0 < α i then
    sign k α i • ((L i)^jump p (α i)) (F (down α i))
  else 0
end RankCriteria.KoszulRows

namespace RankCriteria.KoszulSpike
open Module
open KoszulRows
variable {ι k V : Type*} [Fintype ι] [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V]
def spike (β : ι → ℕ) (v : V) (α : ι → ℕ) : V := by
  classical
  exact if α = β then v else 0
end RankCriteria.KoszulSpike

namespace RankCriteria.EndpointBasis
open Module
open CyclicData CyclicStage KoszulRows KoszulSpike
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [LinearOrder ι]
def atom (k : Type*) [Field k] (x : X) (y : X) : k := by
  classical
  exact if y = x then 1 else 0
def pulse (k : Type*) [Field k] (b : A) (x : X) (c : A) : X → k := by
  classical
  exact if c = b then atom k x else 0
end RankCriteria.EndpointBasis

namespace RankCriteria.Rotation
open Module
variable {k X A : Type*} [Field k] [Fintype X]
def pull (k : Type*) [Field k] (τ : Equiv.Perm X) : End k (X → k) where
  toFun f x := f (τ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def average (k : Type*) [Field k] (p a : ℕ) (τ : Equiv.Perm X) : End k (X → k) :=
  ((p-1 : ℕ) : k)⁻¹ • ∑ j ∈ Finset.range (p-1),
    ((a:k)^j)⁻¹ • (pull k τ ^ (a^j) - 1)
def differential (k : Type*) [Field k] (p a : ℕ) (τ : Equiv.Perm X) (n : ℕ) : End k (X → k) :=
  if Even n then average k p a τ else (pull k τ - 1)^(p-1)
def symmetry (k : Type*) [Field k] (a : ℕ) (γ : Equiv.Perm X) (n : ℕ) : End k (X → k) :=
  (a:k)^((n+1)/2) • pull k γ
end RankCriteria.Rotation

namespace RankCriteria.CyclicProjection
open Module
open CyclicData CyclicStage KoszulRows KoszulSpike EndpointBasis
variable {k X A ι : Type*} [Field k] [Fintype ι]
variable [Fintype A] [Fintype X] [LinearOrder ι]
def each (A : Type*) (d : End k (X → k)) : End k (A → X → k) :=
  LinearMap.pi fun b => d.comp (LinearMap.proj b)
end RankCriteria.CyclicProjection

namespace RankCriteria.SlotMaps
open Module
variable {p : ℕ} [Fact p.Prime] {A : Type*}
def rotation (p : ℕ) (A : Type*) : Equiv.Perm (ZMod p → A) where
  toFun f j := f (j-1)
  invFun f j := f (j+1)
  left_inv f := by ext j; simp
  right_inv f := by ext j; simp
def scale (A : Type*) (a : (ZMod p)ˣ) : Equiv.Perm (ZMod p → A) where
  toFun f j := f (a.val*j)
  invFun f j := f (a.inv*j)
  left_inv f := by
    funext j
    change f (a.val * (a.inv * j)) = f j
    rw [← mul_assoc, a.val_inv, one_mul]
  right_inv f := by
    funext j
    change f (a.inv * (a.val * j)) = f j
    rw [← mul_assoc, a.inv_val, one_mul]
def pureRow (p : ℕ) (a : A) : ZMod p → A := fun _ => a
end RankCriteria.SlotMaps

namespace RankCriteria.TensorEntry
open Module
variable {k A J : Type*} [Field k] [Fintype A] [Fintype J] [DecidableEq J]
def power (J : Type*) [Fintype J] [DecidableEq J] (t : Matrix A A k) : Matrix (J → A) (J → A) k :=
  Matrix.of fun y x => ∏ j, t (y j) (x j)
def operate (J : Type*) [Fintype J] [DecidableEq J] (t u : Matrix A A k) :
    End k (A → (J → A) → k) where
  toFun F b x := ∑ c, t b c * ∑ y, power J u y x * F c y
  map_add' F G := by
    funext b x
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' d F := by
    funext b x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro y _
    ring
def total {ι : Type*} (w : A → ι → ℕ) (x : J → A) (i : ι) : ℕ :=
  ∑ j, w (x j) i
def triangular {ι : Type*} [DecidableEq ι] (w : A → ι → ℕ) (i : ι) (t : Matrix A A k) : Prop :=
  (∀ b, t b b = 1) ∧
  ∀ b c, t b c ≠ 0 → b ≠ c → ∀ j, w b j + (if j = i then 1 else 0) ≤ w c j
end RankCriteria.TensorEntry

namespace RankCriteria.MultiBox
open Module
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]
abbrev Box (p s : ℕ) (ι : Type*) [Fintype ι] :=
  {α : ι → Fin p // (∑ i, (α i).val) ≤ s}
def weight (b : Box p s ι) (i : ι) : ℕ := (b.val i).val
def zero (p s : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] : Box p s ι :=
  ⟨0, by simp⟩
def ceiling (p s : ℕ) [Fact p.Prime] (i : ι) : Box p s ι :=
  if h : p-1 ≤ s then
    ⟨fun j => if j = i then ⟨p-1, by have := (Fact.out : p.Prime).two_le; omega⟩ else 0, by
      simpa [apply_ite Fin.val] using h⟩
  else zero p s ι
def lower (i : ι) (b : Box p s ι) : Box p s ι :=
  ⟨fun j => ⟨weight b j - (if j = i then 1 else 0),
    lt_of_le_of_lt (Nat.sub_le _ _) (b.val j).isLt⟩, by
    apply le_trans _ b.property
    exact Finset.sum_le_sum fun j _ => Nat.sub_le _ _⟩
def coeff (p n : ℕ) : ZMod p :=
  if n = 0 then 0 else if n = 1 then -1 else 1
def step (p s : ℕ) [Fact p.Prime] (i : ι) : Matrix (Box p s ι) (Box p s ι) (ZMod p) :=
  Matrix.of fun b c => if b = lower i c then coeff p (weight c i) else 0
def forward (p s : ℕ) [Fact p.Prime] (i : ι) : Matrix (Box p s ι) (Box p s ι) (ZMod p) :=
  1 + step p s i
def digit (n : ℕ) (x : ZMod p) : ZMod p :=
  if n = 0 then 1 else -(x.val.choose n : ZMod p)
def basisFun (b : Box p s ι) (x : ι → ZMod p) : ZMod p :=
  ∏ i, digit (weight b i) (-x i)
end RankCriteria.MultiBox

namespace RankCriteria.PolynomialSpace
open Module
open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]
def ordinary (b : Box p s ι) (x : ι → ZMod p) : ZMod p :=
  ∏ i, (x i)^(weight b i)
end RankCriteria.PolynomialSpace

namespace RankCriteria.OrbitOperators
open Module
open MultiBox
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p s : ℕ} [Fact p.Prime]
    {R C : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
def back (C : Type*) [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
    (J : Ideal R) (y : ι → J) (i : ι) : End (ZMod p) C :=
  ((1 + (y i).val)^(p-1) • (1 : End R C)).restrictScalars (ZMod p)
end RankCriteria.OrbitOperators

namespace RankCriteria.DiagonalChange
open Module
variable {k D C : Type*} [Field k] [AddCommGroup D] [Module k D] [AddCommGroup C] [Module k C]
def periodic (p : ℕ) (R : End k D) (j : ℕ) : End k D :=
  if Even j then R - 1 else (R-1)^(p-1)
def changed (p a : ℕ) (R : End k D) (j : ℕ) : End k D :=
  if Even j then ((p-1 : ℕ) : k)⁻¹ • ∑ t ∈ Finset.range (p-1),
    ((a:k)^t)⁻¹ • (R^(a^t) - 1)
  else (R-1)^(p-1)
end RankCriteria.DiagonalChange

namespace RankCriteria.FiniteTests
open Module
variable {p : ℕ} [Fact p.Prime] {k C V : Type*} [Field k] [Algebra (ZMod p) k]
    [AddCommGroup C] [Module (ZMod p) C] [AddCommGroup V] [Module k V]
def embed (k : Type*) [Field k] [Algebra (ZMod p) k] (u : C →ₗ[ZMod p] ZMod p) :
    C →ₗ[ZMod p] k := (Algebra.linearMap (ZMod p) k).comp u
end RankCriteria.FiniteTests

namespace RankCriteria.ScalarClasses
open Module
open FiniteTests
variable {p : ℕ} [Fact p.Prime] {R C : Type*}
    [CommRing R] [Algebra (ZMod p) R] [AddCommGroup C] [Module (ZMod p) C]
    [Module R C] [IsScalarTower (ZMod p) R C]
variable {k V : Type*} [Field k] [Algebra (ZMod p) k] [AddCommGroup V] [Module k V]
def cycles (k : Type*) [Field k] [Algebra (ZMod p) k] (J : Ideal R) (bd : End R C)
    (s : ℕ) : Submodule k (C →ₗ[ZMod p] k) where
  carrier := {u | (∀ c, u (bd c) = 0) ∧ ∀ r ∈ J^(s+1), ∀ c, u (r • c) = 0}
  zero_mem' := ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu,hwu⟩ ⟨hv,hwv⟩
    exact ⟨by simp [hu,hv],fun r hr c => by simp [hwu r hr,hwv r hr]⟩
  smul_mem' := by
    rintro a u ⟨hu,hwu⟩
    exact ⟨by simp [hu],fun r hr c => by simp [hwu r hr]⟩
def fixed (k : Type*) [Field k] [Algebra (ZMod p) k] (J : Ideal R) (bd : End R C)
    (s : ℕ) {Γ : Type*} (e : Γ → C) (deg : Γ → ℕ) (n : ℕ) :
    Submodule k (C →ₗ[ZMod p] k) where
  carrier := {u | u ∈ cycles k J bd s ∧ ∀ x, deg x ≠ n → ∀ r : R, u (r • e x) = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu,hwu⟩ ⟨hv,hwv⟩
    exact ⟨Submodule.add_mem _ hu hv,fun x hx r => by simp [hwu x hx,hwv x hx]⟩
  smul_mem' := by
    rintro a u ⟨hu,hwu⟩
    exact ⟨Submodule.smul_mem _ a hu,fun x hx r => by simp [hwu x hx]⟩
end RankCriteria.ScalarClasses

namespace RankCriteria.CochainClass
open Module
variable {p : ℕ} [Fact p.Prime] {R C V : Type*}
    [CommRing R] [Algebra (ZMod p) R] [AddCommGroup C] [Module (ZMod p) C]
    [Module R C] [IsScalarTower (ZMod p) R C] [AddCommGroup V] [Module (ZMod p) V]
def filtered (J : Ideal R) (bd : End R C) (q : (C →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] V) (s : ℕ) :
    Submodule (ZMod p) V where
  carrier := {v | ∃ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) ∧
    (∀ r ∈ J^(s+1), ∀ c, u (r • c) = 0) ∧ q u = v}
  zero_mem' := ⟨0,fun _ => rfl,fun _ _ _ => rfl,map_zero q⟩
  add_mem' := by
    rintro a b ⟨u,hu,hwu,rfl⟩ ⟨v,hv,hwv,rfl⟩
    exact ⟨u+v,by simp [hu,hv],fun r hr c => by simp [hwu r hr,hwv r hr],map_add q _ _⟩
  smul_mem' := by
    rintro a b ⟨u,hu,hwu,rfl⟩
    exact ⟨a • u,by simp [hu],fun r hr c => by simp [hwu r hr],map_smul q _ _⟩
def homogeneous {Γ : Type*} (e : Γ → C) (deg : Γ → ℕ) (n : ℕ)
    (u : C →ₗ[ZMod p] ZMod p) (R : Type*) [CommRing R] [Module R C] : Prop :=
  ∀ x, deg x ≠ n → ∀ r : R, u (r • e x) = 0
end RankCriteria.CochainClass

namespace RankCriteria.ClassStructure
open Module
open ScalarClasses
variable {p : ℕ} [Fact p.Prime] {R C k ι : Type*}
    [CommRing R] [Algebra (ZMod p) R] [AddCommGroup C] [Module (ZMod p) C]
    [Module R C] [IsScalarTower (ZMod p) R C] [Field k] [Algebra (ZMod p) k] [Fintype ι] [CharP R p]
variable {V A U : Type*} [Ring V] [Algebra k V] [Ring A] [Algebra k A]
    [AddCommGroup U] [Module k U]
def level (J : Ideal R) (bd : End R C) (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (inc : A →ₐ[k] V) (j : ℕ) : Submodule k A :=
  ((cycles (p := p) k J bd j).map q).comap inc.toLinearMap
end RankCriteria.ClassStructure

namespace RankCriteria.Planes
open Module
variable {k X Y V W : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k V] [FiniteDimensional k W]
def plane (F : X →ₗ[k] Y →ₗ[k] V) : Submodule k V :=
  Submodule.span k {z | ∃ x y, F x y = z}
def side (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) : X →ₗ[k] V →ₗ[k] Y →ₗ[k] W where
  toFun x := (F x).flip
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
def width (F : X →ₗ[k] Y →ₗ[k] V) := finrank k (plane F)
def cut (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) (t : V) :=
  LinearMap.ker ((side F).flip t)
def value (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) (t : V) :=
  finrank k (LinearMap.range ((side F).flip t))
end RankCriteria.Planes

namespace RankCriteria.LayerDimensions
open Module
variable {k R V F : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [FiniteDimensional k V] [AddCommGroup F] [Module k F]
def radical (k : Type*) [Field k] [Algebra k R] [Module k V] [IsScalarTower k R V]
    (I : Ideal R) (W : Submodule R V) (i : ℕ) : Submodule k V :=
  ((I ^ i) • W).restrictScalars k
def widths (k : Type*) [Field k] [Algebra k R] [Module k V] [IsScalarTower k R V]
    (I : Ideal R) (W : Submodule R V) (i : ℕ) : ℕ :=
  finrank k (radical k I W i) - finrank k (radical k I W (i+1))
def tests (I : Ideal R) (f : V →ₗ[k] F) (P i : ℕ) : Submodule k V where
  carrier := {v | ∀ a ∈ I^(P-i), f (a • v) = 0}
  add_mem' := by intro v w hv hw a ha; rw [smul_add, map_add, hv a ha, hw a ha, zero_add]
  zero_mem' := by intro a _; rw [smul_zero, map_zero]
  smul_mem' := by
    intro c v hv a ha
    rw [show a • c • v = c • a • v from smul_comm a c v, map_smul, hv a ha, smul_zero]
def layer (I : Ideal R) (W : Submodule R V) (f : V →ₗ[k] F) (P i : ℕ) : ℕ :=
  finrank k ↥((radical k I W i).map (tests I f P i).mkQ)
end RankCriteria.LayerDimensions

namespace RankCriteria.PolyImage
open Module
open Planes
variable {k R T : Type*} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]
def mon {c r : ℕ} {I : Ideal R} (z : Fin (c+1) → I) (b : Sym (Fin (c+1)) r) : R :=
  ((b : Multiset (Fin (c+1))).map (fun j => (z j).val)).prod
end RankCriteria.PolyImage

namespace RankCriteria.Joint
open Module
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
def evalVec (F : Submodule k (Module.End k T)) (t : T) : F →ₗ[k] T where
  toFun a := a.val t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def evalDual (F : Submodule k (Module.End k T)) (φ : Dual k T) :
    F →ₗ[k] Dual k T where
  toFun a := φ.comp a.val
  map_add' a b := LinearMap.ext fun x => φ.map_add (a.val x) (b.val x)
  map_smul' c a := LinearMap.ext fun x => φ.map_smul c (a.val x)
def joint (F : Submodule k (Module.End k T)) (t : T) (φ : Dual k T) :
    F →ₗ[k] T × Dual k T :=
  (evalVec F t).prod (evalDual F φ)
def pairEval (t : T) (φ : Dual k T)
    (p : MvPolynomial (Dual k (T × Dual k T)) k) : k :=
  MvPolynomial.eval (fun f : Dual k (T × Dual k T) => f (t, φ)) p
variable [FiniteDimensional k T]
end RankCriteria.Joint

namespace RankCriteria.StringKernel
open Module
open Joint
variable {k T L : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L] [Infinite k]
def ends (t : T) (φ : Dual k T) : End k T →ₗ[k] T × Dual k T where
  toFun a := (a t, φ.comp a)
  map_add' a b := Prod.ext rfl (LinearMap.ext fun x => φ.map_add (a x) (b x))
  map_smul' c a := Prod.ext rfl (LinearMap.ext fun x => φ.map_smul c (a x))
end RankCriteria.StringKernel

namespace RankCriteria.MinorEntry
open Module
open MvPolynomial Matrix
variable {k ι m n : Type*} [Field k] [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
def polynomial (Z : ι → Matrix m n k) : Matrix m n (MvPolynomial ι k) :=
  Matrix.of fun a b => ∑ i, X i * C (Z i a b)
def pencil (Z : ι → Matrix m n k) (u : ι → k) : Matrix m n k :=
  ∑ j, u j • Z j
end RankCriteria.MinorEntry

namespace RankCriteria.MinorSpan
open Module
open MvPolynomial Matrix
variable {k ι m n : Type*} [Field k] [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [DecidableEq ι]
open MinorEntry
def minors (Z : ι → Matrix m n k) (r : ℕ) :=
  Submodule.span k {f | ∃ (a : Fin r → m) (b : Fin r → n), ((polynomial Z).submatrix a b).det = f}
end RankCriteria.MinorSpan

namespace RankCriteria.TraceWord
open Module
variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
def operator {E : Type*} [AddCommGroup E] [Module k E] (g : ι → End k E) (l : List ι) :
    End k E := (l.map fun a => g a - 1).prod
def cost (c : ι → ℕ) (l : List ι) := (l.map c).sum
end RankCriteria.TraceWord

namespace RankCriteria.Survival
open Module
open TraceWord
variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
def outside (q : ι → Bool) (a : ι) : ℕ := if q a then 1 else 0
def inside (q : ι → Bool) (a : ι) : ℕ := if q a then 0 else 1
end RankCriteria.Survival

namespace RankCriteria.SegmentCount
open Module
open Finset
def capacity (P s b : ℕ) := s / P * min P b + min (s % P) b
end RankCriteria.SegmentCount

namespace RankCriteria.FlagImages
open Module
open ExteriorRows Projection Lowering
variable {k G I D : Type*} [Field k] [AddCommGroup G] [Module k G]
    [AddCommGroup D] [Module k D] {r n : ℕ}
variable {Γ : Type*}
def remove (E : Γ → List (Fin r ⊕ I) → G →ₗ[k] k) (a : Fin r) :
    G →ₗ[k] Γ → List (Fin r ⊕ I) → k := by
  classical
  exact LinearMap.pi (fun γ => LinearMap.pi (fun l =>
    if ∀ i ∈ l, a.val < position i then E γ (.inl a :: l) else 0))
def removeOne (E : List (Fin r ⊕ I) → G →ₗ[k] k) (a : Fin r) :
    G →ₗ[k] (I → k) × (Fin r → k) :=
  (LinearMap.pi fun i => E [.inl a, .inr i]).prod
    (LinearMap.pi fun j => if a < j then E [.inl a, .inl j] else 0)
end RankCriteria.FlagImages

namespace RankCriteria.CyclicAction
open Module
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
def action (k : Type*) [Field k] [Algebra k R] [Module k V] [IsScalarTower k R V]
    (a : R) : End k V where
  toFun z := a • z
  map_add' _ _ := smul_add _ _ _
  map_smul' c z := smul_comm a c z
end RankCriteria.CyclicAction

namespace RankCriteria.SharpData
open Module
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]
def values (S : Submodule k (D →ₗ[k] Dual k D)) (u : D) : Submodule k (Dual k D) :=
  S.map ({toFun := fun B => B u, map_add' := by intros; rfl, map_smul' := by intros; rfl} : (D →ₗ[k] Dual k D) →ₗ[k] Dual k D)
def radical (A : Submodule k (D →ₗ[k] Dual k D)) : Submodule k D where
  carrier := {z | ∀ B ∈ A, B z = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy B h; rw [map_add,hx B h,hy B h,add_zero]
  smul_mem' := by intro a x hx B h; rw [map_smul,hx B h,smul_zero]
def dimension (A : Submodule k (D →ₗ[k] Dual k D)) :=
  finrank k D - finrank k (radical A)
def pairs (S A : Submodule k (D →ₗ[k] Dual k D)) :=
  ∀ x y, (∀ B ∈ S, B x y = 0) → ∀ B ∈ A, B x y = 0
end RankCriteria.SharpData

namespace RankCriteria.DegreeOne
abbrev E (p h : ℕ) := Multiplicative (Fin h → ZMod p)
abbrev R (p h : ℕ) := MonoidAlgebra ℤ (E p h)
abbrev C (p h m : ℕ) := Fin m → R p h
abbrev Exponents (p h : ℕ) := Fin h → Fin p
def augmentation (p h : ℕ) : Ideal (R p h) :=
  Ideal.span (Set.range fun g : E p h => MonoidAlgebra.of ℤ (E p h) g - 1)
def monomial (p h : ℕ) (e : Exponents p h) : R p h :=
  ∏ i : Fin h,
    (MonoidAlgebra.of ℤ (E p h)
      (Multiplicative.ofAdd (Pi.single i (1 : ZMod p))) - 1) ^ (e i).val
def degree {p h : ℕ} (e : Exponents p h) : ℕ :=
  ∑ i, (e i).val
def betaBound (p h s : ℕ) : ℕ :=
  let N := h * (p - 1)
  if s = 0 then 0 else if s < N then min (N - 1) (s + (p - 1) - 1) else N
variable {p h l m n : ℕ}
def weightLE (s : ℕ) (u : C p h m) : Prop :=
  ∀ j, ∀ a ∈ augmentation p h ^ (s + 1), ∃ b : R p h, a * u j = p • b
def filtered (A : Matrix (Fin m) (Fin l) (R p h)) (s : ℕ) (u : C p h m) : Prop :=
  ∃ a : C p h l, weightLE s (u - A.mulVec a)
end RankCriteria.DegreeOne

namespace RankCriteria.QuotientModel
open Module
open Division
variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
variable {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k V] [FiniteDimensional k M]
def readings (B : ι → End k M) (f : M →ₗ[k] V) : M →ₗ[k] (List ι → V) :=
  LinearMap.pi fun l => f.comp (l.map B).prod
end RankCriteria.QuotientModel

namespace RankCriteria.WeightRange
open Module
open PairCount
variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype α] [DecidableEq α]
def occupied (v : Finset α → V) (w : α → ℕ) (s : ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun A : Finset α => A.card = s ∧ v A ≠ 0).image (weight w)
end RankCriteria.WeightRange

namespace RankCriteria.Relations
universe u v w z
variable {k : Type u} [Field k]
variable {D : Type v} [AddCommGroup D] [Module k D]
variable {T : Type w} [AddCommGroup T] [Module k T]
variable {ι : Type z}
def commutator (P A : Module.End k T) : Module.End k T :=
  P * A - A * P
def Mixed (X Y : D →ₗ[k] Module.End k T) (η : D →ₗ[k] D →ₗ[k] k) : Prop :=
  ∀ u v, commutator (X u) (Y v) - commutator (X v) (Y u) =
    η u v • (1 : Module.End k T)
def components (X : D →ₗ[k] Module.End k T) : Set (D → D → k) :=
  Set.range (fun ℓ : Module.Dual k (Module.End k T) =>
    fun u v => ℓ (X u * X v))
def relationMap [Fintype ι] (η : D →ₗ[k] D →ₗ[k] k) (a b : ι → D) :
    Module.End k D :=
  ∑ i, ((η (b i)).smulRight (a i) + (η (a i)).smulRight (b i))
def implementer [Fintype ι] (X Y : D →ₗ[k] Module.End k T) (a b : ι → D) :
    Module.End k T :=
  ∑ i, (X (a i) * Y (b i) + Y (a i) * X (b i))
def linearVar (B : Module.Basis ι k D) : D →ₗ[k] MvPolynomial ι k :=
  B.constr k (fun i => MvPolynomial.X i)
def augPower (X : D →ₗ[k] Module.End k T) (n : ℕ) :
    Submodule k (Module.End k T) :=
  (⨆ m : ℕ, (LinearMap.range X) ^ (m + 1)) ^ (n + 1)
def nextLayer (X : D →ₗ[k] Module.End k T) (n : ℕ) :
    Submodule k ↥(augPower X n) :=
  (augPower X (n + 1)).comap (augPower X n).subtype
def symPair (f g : D → k) : D → D → k :=
  fun w t => f w * g t + f t * g w
end RankCriteria.Relations

namespace RankCriteria.Iteration
open Module
universe v
variable {k D : Type*} [Field k] {n : ℕ}
def Planes (η : D → D → k) (u w : Fin n → D) : Prop :=
  (∀ i, η (u i) (w i) = 1) ∧
  ∀ i j, i ≠ j → η (u i) (u j) = 0 ∧ η (u i) (w j) = 0 ∧
    η (w i) (u j) = 0 ∧ η (w i) (w j) = 0
variable {T : Type v} [AddCommGroup T] [Module k T]
def Extra (X : D → End k T) (η : D → D → k) (u w : Fin n → D) : Prop :=
  ∃ (a b : D) (A B : End k T) (c : k), c ≠ 0 ∧
    (∀ i, η (u i) a = 0 ∧ η (w i) a = 0 ∧ η (u i) b = 0 ∧ η (w i) b = 0) ∧
    X a * B - B * X a - (X b * A - A * X b) = c • (1 : End k T)
variable [FiniteDimensional k T]
variable [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
end RankCriteria.Iteration

namespace RankCriteria.Flag
variable {k D W G : Type*} [Field k]
variable [AddCommGroup D] [Module k D]
variable [AddCommGroup W] [Module k W]
variable [AddCommGroup G] [Module k G]
variable (B : D →ₗ[k] W →ₗ[k] G)
def cut (H : Submodule k D) (S : Submodule k G) (w : W) :
    Submodule k D :=
  H ⊓ S.comap (B.flip w)
def grow (H : Submodule k D) (S : Submodule k G) (w : W) :
    Submodule k G :=
  S ⊔ H.map (B.flip w)
inductive Steps (B : D →ₗ[k] W →ₗ[k] G) :
    Submodule k D → Submodule k G → List W →
    Submodule k D → Submodule k G → Prop where
  | nil (H : Submodule k D) (S : Submodule k G) :
      Steps B H S [] H S
  | cons {H K : Submodule k D} {S T : Submodule k G} {ws : List W}
      (w : W)
      (outside : ¬ H.map (B.flip w) ≤ S)
      (decrease : cut B H S w < H)
      (increase : S < grow B H S w)
      (balance :
        Module.finrank k (cut B H S w) + Module.finrank k (grow B H S w) =
          Module.finrank k H + Module.finrank k S)
      (tail : Steps B (cut B H S w) (grow B H S w) ws K T) :
      Steps B H S (w :: ws) K T
variable [FiniteDimensional k D] [FiniteDimensional k G]
end RankCriteria.Flag

end
