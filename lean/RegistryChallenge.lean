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

noncomputable section

namespace RankCriteria.NilThreshold
open Module
variable {k T : Type*} [Field k] [Infinite k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
/-- 3.1. Over an infinite field of characteristic zero or greater than b, a pairwise commuting subspace of nilpotent operators on a finite-dimensional space has a cut of codimension at most floor(dim T / (b+1)) killing every product of length 2b+2. -/
theorem cut (b : ℕ) (hchar : ringChar k = 0 ∨ b < ringChar k)
    (N : Submodule k (End k T))
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, Commute x y) (hn : ∀ x ∈ N, IsNilpotent x) :
    ∃ H : Submodule k (End k T), H ≤ N ∧
      finrank k (N ⧸ H.comap N.subtype) ≤ finrank k T / (b+1) ∧
      ∀ a : Fin (2*b+2) → End k T, (∀ i, a i ∈ H) → (List.ofFn a).prod = 0 := by sorry
end RankCriteria.NilThreshold

namespace RankCriteria.Asymptotic
open Module
/-- 3.2, algebraic part. For natural numbers p and m with p at least one million and m at most p to the power 5/3 divided by 100, the numerical condition on q = ceil(m/p) holds. The transfer argument is separate. -/
theorem threshold (p m : ℕ) (hp : 1000000 ≤ p)
    (hm : (m : ℝ) ≤ (p : ℝ)^((5:ℝ)/3) / 100) :
    let q := (m+p-1)/p
    560 * (q : ℝ) * Real.sqrt q < (p : ℝ) := by sorry
/-- 3.2, algebraic part. If layer sizes sum to at most p times positive q and the numerical test holds, a thin intermediate layer exists with the required margins. -/
theorem middle (p q m : ℕ) (g : ℕ → ℕ) (hq : 0 < q) (hm : m ≤ p*q)
    (hs : (∑ i ∈ Finset.range p, g i) ≤ m)
    (hp : 560 * (q : ℝ) * Real.sqrt q < (p : ℝ)) :
    ∃ t, p ≤ 4*t ∧ 2*t ≤ p ∧ g t ≤ 5*q ∧ 5*q < t ∧ t + g t + 1 ≤ p - 1 := by sorry
end RankCriteria.Asymptotic

namespace RankCriteria.CyclicModule
open Module
open WordLevel Grouped CyclicAction
variable {k R V W L ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [AddCommGroup W] [Module k W] [AddCommGroup L] [Module k L]
variable [Infinite k] [Fintype ι] [FiniteDimensional k V] [FiniteDimensional k R]
    [FiniteDimensional k L]
open Finset NormIncidence IncidenceWord
/-- 3.4, algebraic part. For the given finite-dimensional module over an infinite field with the stated decomposition, input and output data, one sequence of increments with bounded partial sums controls independent selections active at 2^i of width at most 2^j for j+3 ≤ i. -/
theorem increments (x : R) (B : L →ₗ[k] R)
    (hR : ∀ z : R, ∃ n, z ∈ level x B n)
    (U : Submodule k V)
    (hgen : ∀ S : Submodule k V, U ≤ S → (∀ a : R, ∀ z ∈ S, a • z ∈ S) → S = ⊤)
    (e : ι → R) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (h1 : ∑ i, e i = 1) (hne : ∀ i, ∃ z : V, e i • z ≠ 0)
    (ε : ι → R →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (hi : Function.Injective (fun i => (ε i).toLinearMap.comp B)) (v : L) (hv : B v = 1)
    (q : ℕ) (hq : 0 < q) (hxn : IsNilpotent x)
    (ψ : V →ₗ[k] W) (hψ : ∀ z : V, ψ (x^q • z) = 0)
    (hu : ∀ z ∈ U, ψ z = 0)
    (hk : ∀ z, ψ z = 0 → ψ (x • z) = 0)
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0) :
    let d := finrank k (LinearMap.ker (action k (V := V) x))
    let w := fun i => finrank k ↥(LinearMap.range (action k (V := V) (e i)) ⊓ LinearMap.ker (action k x))
    ∃ G : ℕ → ℕ, (∀ N, ∑ i ∈ range N, G i ≤ d*q) ∧
      ∀ i j r : ℕ, j+3 ≤ i → ∀ l : Fin r → ι,
        LinearIndependent k (fun b => (ε (l b)).toLinearMap.comp B) →
        (∀ b, ∃ z : V, ψ (x^(2^i+2^i) • e (l b) • z) ≠ 0) → (∀ b, w (l b) ≤ 2^j) →
        r * (2^i)^2 ≤ 8 * 2^j * G i := by sorry
/-- 3.2, algebraic part. For the stated module over an infinite field of characteristic P+1, the operator, component, output and numerical hypotheses yield cuts annihilating the indicated products under the initial and shifted output maps. In one adapted basis every assignment to nonempty sets of slots satisfying the degree and inside restrictions has at least as many slots as variables. -/
theorem basis (x : R) (B : L →ₗ[k] R)
    (hR : ∀ z : R, ∃ n, z ∈ level x B n)
    (U : Submodule k V)
    (hgen : ∀ S : Submodule k V, U ≤ S → (∀ a : R, ∀ z ∈ S, a • z ∈ S) → S = ⊤)
    (e : ι → R) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (h1 : ∑ i, e i = 1) (hne : ∀ i, ∃ z : V, e i • z ≠ 0)
    (ε : ι → R →ₐ[k] k) (hn : ∀ i t, ε i t = 0 → IsNilpotent (e i * t))
    (hi : Function.Injective (fun i => (ε i).toLinearMap.comp B)) (v : L) (hv : B v = 1)
    (q : ℕ) (hq : 0 < q) (hxn : IsNilpotent x)
    (ψ : V →ₗ[k] W) (hψ : ∀ z : V, ψ (x^q • z) = 0)
    (hu : ∀ z ∈ U, ψ (x • z) = 0)
    (hk : ∀ z, ψ z = 0 → ψ (x • z) = 0)
    (hy : ∀ y z, ψ z = 0 → ψ ((x*B y) • z) = 0)
    (P : ℕ) [CharP k (P+1)] (hp : 0 < P)
    (d : ℕ) (hdim : finrank k (LinearMap.ker (action k (V := V) x)) ≤ d)
    (hd : d ≤ 5*q) (hlarge : 560*(q : ℝ)*Real.sqrt q < (P:ℝ)+1) :
    let D := 2*⌈Real.sqrt d⌉₊+2
    ∃ H : ℕ → Submodule k L, Monotone H ∧
      (∀ l : List L, l.length = D*q → (∀ y ∈ l, y ∈ H 0) →
        ∀ z : V, ψ ((l.map B).prod • z) = 0) ∧
      (∀ j, ∀ l : List L, l.length = D*q → (∀ y ∈ l, y ∈ H (j+1)) →
        ∀ z : V, ψ (x • x^(2^j+2^j) • (l.map B).prod • z) = 0) ∧
      ∃ v : Basis (Fin (finrank k L)) k L,
        (∀ j ≤ Nat.log 2 q + 1, (outside (H j) v).card = finrank k L - finrank k (H j)) ∧
        ∀ s : ℕ, ∀ t : Fin (finrank k L) → Fin P → Finset (Fin s),
          (∀ b c, (t b c).Nonempty) →
          (∀ i, degree t i ≤ P+q) →
          (∀ i, P+1 ≤ degree t i → (∑ a ∈ (outside (H 0) v)ᶜ, linear t i a) ≤ D*q) →
          (∀ j ∈ range (Nat.log 2 q + 1), ∀ i, P+(2*2^j+2) ≤ degree t i →
            (∑ a ∈ (outside (H (j+1)) v)ᶜ, linear t i a) ≤ D*q) →
          finrank k L ≤ s := by sorry
end RankCriteria.CyclicModule

namespace RankCriteria.DividedModel
open Module
open Division WordChange
variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
variable [FiniteDimensional k V]
/-- 3.3. For a finite-dimensional module over a commutative algebra with the given ideal generators and a nilpotent x generating the ideal image on W, a quotient with the indicated kernel bound admits commuting divided operators and generation from the distinguished input. At a ≥ d+1 the recovery identity holds for words of length at most a. -/
theorem construct (J : Ideal R) (y : ι → J) (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (x : J) (t : ℕ)
    (hx : Generates J (layer J V t) x) (hnx : IsNilpotent x.val)
    (d : ℕ) (hd : finrank k (layer J V t ⧸ (J • (⊤ : Submodule R (layer J V t)))) = d) :
    let W := layer J V t
    let Q := T J (d+1) W
    let ρ := proj J (d+1) W
    Function.Surjective ρ ∧ (∀ w, ρ w = 0 → x.val ^ (d+1) • w = 0) ∧
    ∃ B : J →ₗ[R] End R Q,
      Divides J (d+1) W x B ∧ B x = 1 ∧
      (∀ s r : J, Commute (B s) (B r)) ∧
      (∀ s : J, ∀ w, ρ (s.val • w) = x.val • (B s (ρ w))) ∧
      (∀ S : Submodule k Q, (input J (d+1) V t x).restrictScalars k ≤ S →
        (∀ i, ∀ z ∈ S, B (y i) z ∈ S) → S = ⊤) ∧
      ∀ a : ℕ, d+1 ≤ a →
        ∃ ψ : Q →ₗ[R] W, (∀ w, ψ (ρ w) = x.val ^ a • w) ∧
          ∀ l : List J, l.length ≤ a → ∀ w : W,
            ψ ((l.map B).prod (ρ w)) =
              (x.val ^ (a-l.length) * (l.map Subtype.val).prod) • w := by sorry
end RankCriteria.DividedModel

namespace RankCriteria.PowerProjection
open Module
open MultiBox TensorEntry SlotMaps Rotation CyclicData CyclicStage KoszulRows KoszulSpike EndpointBasis
/-- 4.6, algebraic part. For every prime and degree bound at most p minus one, a basis of polynomial functions has the indicated translation matrices. The cochain equations have rows invariant under the stated character-weighted scaling. On cyclically invariant inputs the initial row induces multiplication of functions. -/
theorem projection (p s : ℕ) [Fact p.Prime] (hs : s ≤ p-1) (ι : Type*) [Fintype ι] [LinearOrder ι] :
    let A := Box p s ι
    let t := fun i : ι => forward p s i
    let L := fun i => operate (ZMod p) (t i) (t i ^ (p-1)) - 1
    Submodule.span (ZMod p) (Set.range fun b : A => basisFun b) =
      Submodule.span (ZMod p) (Set.range fun b : A => PolynomialSpace.ordinary b) ∧
    LinearIndependent (ZMod p) (fun b : A => basisFun b) ∧
    (∀ (i : ι) (b : A) (x : ι → ZMod p), basisFun b (x - Pi.single i 1) =
      ∑ c : A, t i c b * basisFun c x) ∧
    ∃ a : (ZMod p)ˣ, (∀ j : ℕ, 0 < j → j < p-1 → a.val^j ≠ 1) ∧
    ∃ F : ℕ → Rows (ZMod p) ι A (ZMod p → A),
      F 0 = spike 0 (fun b => atom (ZMod p) (pureRow p b)) ∧
      (∀ n, supported p weight (total weight) n (F n) ∧
        act (symmetry (ZMod p) a.val.val (scale A a) n) (F n) = F n) ∧
      (∀ (c : (ZMod p → A) → ZMod p), (∀ x, c (rotation p A x) = c x) →
        ∀ y : ι → ZMod p,
        (∑ b, (∑ x, F 0 0 b x * c x) * basisFun b y) =
          ∑ x, c x * ∏ j, basisFun (x j) y) ∧
      ∀ n, act (differential (ZMod p) p a.val.val (rotation p A) n) (F (n+1)) =
        fun α => ∑ i, term p L i (F n) α := by sorry
end RankCriteria.PowerProjection

namespace RankCriteria.PowerCup
open Module
open MultiBox OrbitOperators SlotMaps DiagonalChange
variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {R C D : Type*} [AddCommGroup D] [Module (ZMod p) D] [CommRing R] [Algebra (ZMod p) R] [CharP R p]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open ScalarClasses CochainClass FiniteTests
variable {k V : Type*} [Field k] [Algebra (ZMod p) k] [Ring V] [Algebra k V] [CharP V p]
    {I : Type*} [Fintype I]
/-- 4.7, algebraic part. For an odd prime p and the stated free chain, cyclic diagonal and cohomology data, the pth power of a class with a homogeneous even representative of filtration at most s has filtration at most s for s at most p minus one. This holds over every field extending the prime field. -/
theorem preserve (hp : Odd p) (s : ℕ) (hs : s ≤ p-1)
    (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (e : Basis ((ι → ZMod p) × Ω) (ZMod p) C)
    (hfree : ∀ i x, back (p := p) C J y i (e x) = e (x.1 - Pi.single i 1, x.2))
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (deg : ((ι → ZMod p) × Ω) → ℕ)
    (tensor : (ZMod p → C) → D)
    (span : Submodule.span (ZMod p) (Set.range fun b : ZMod p → ((ι → ZMod p) × Ω) => tensor (e ∘ b)) = ⊤)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (bd : End R C) (hbd : ∀ c, bd (bd c) = 0) (d σ : End (ZMod p) D)
    (hd : ∀ b : ZMod p → ((ι → ZMod p) × Ω), ∃ ε : ZMod p → ZMod p, d (tensor (e ∘ b)) =
      ∑ j, ε j • tensor (Function.update (e ∘ b) j (bd (e (b j)))))
    (hr : ∀ b : ZMod p → ((ι → ZMod p) × Ω), σ (tensor (e ∘ b)) =
      (-1 : ZMod p)^(deg (b (-1)) * ∑ j ∈ Finset.univ.erase (-1), deg (b j)) •
        tensor (e ∘ (rotation p ((ι → ZMod p) × Ω) b)))
    (g : ι → End (ZMod p) D)
    (hg : ∀ i c, g i (tensor c) = tensor (back (p := p) C J y i ∘ c))
    (Δ : ℕ → C →ₗ[ZMod p] D)
    (hgrade : ∀ j x, Δ j (e x) ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → ((ι → ZMod p) × Ω), (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v})
    (hΔ : ∀ j i c, Δ j (back (p := p) C J y i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p σ j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (z : I → C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (hq : ∀ B : C →ₗ[ZMod p] k, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (hcup : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R →
      q (embed k u) ^ p = q (embed k ((read (fun _ => u)).comp (Δ 0))))
    (hcentral : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R → ∀ v : V, Commute (q (embed k u)) v) :
    ∀ n, Even n → ∀ v ∈ (fixed (p := p) k J bd s e deg n).map q,
      v ^ p ∈ (cycles (p := p) k J bd s).map q := by sorry
end RankCriteria.PowerCup

namespace RankCriteria.CupApplications
open Module
open MultiBox OrbitOperators SlotMaps DiagonalChange
variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {R C D : Type*} [AddCommGroup D] [Module (ZMod p) D] [CommRing R] [Algebra (ZMod p) R] [CharP R p]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open ScalarClasses CochainClass FiniteTests ClassStructure CupData Weight CupTable
variable {k V : Type*} [Field k] [Algebra (ZMod p) k] [Ring V] [Algebra k V] [CharP V p]
    {I : Type*} [Fintype I]
variable {A U : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup U] [Module k U] {m n : ℕ}
/-- 4.8, algebraic part. For an odd prime and signed monomials with the specified generators in a finite-dimensional algebra, the logarithmic filtration bound, a divisor-closed basis and the dimension bound for nonzero transfer follow from the stated cochain data. This treats the first family of letters. -/
theorem dimension (hp : Odd p)
    (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (e : Basis ((ι → ZMod p) × Ω) (ZMod p) C)
    (hfree : ∀ i x, back (p := p) C J y i (e x) = e (x.1 - Pi.single i 1, x.2))
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (deg : ((ι → ZMod p) × Ω) → ℕ)
    (tensor : (ZMod p → C) → D)
    (span : Submodule.span (ZMod p) (Set.range fun b : ZMod p → ((ι → ZMod p) × Ω) => tensor (e ∘ b)) = ⊤)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (bd : End R C) (hbd : ∀ c, bd (bd c) = 0) (d σ : End (ZMod p) D)
    (hd : ∀ b : ZMod p → ((ι → ZMod p) × Ω), ∃ ε : ZMod p → ZMod p, d (tensor (e ∘ b)) =
      ∑ j, ε j • tensor (Function.update (e ∘ b) j (bd (e (b j)))))
    (hr : ∀ b : ZMod p → ((ι → ZMod p) × Ω), σ (tensor (e ∘ b)) =
      (-1 : ZMod p)^(deg (b (-1)) * ∑ j ∈ Finset.univ.erase (-1), deg (b j)) •
        tensor (e ∘ (rotation p ((ι → ZMod p) × Ω) b)))
    (g : ι → End (ZMod p) D)
    (hg : ∀ i c, g i (tensor c) = tensor (back (p := p) C J y i ∘ c))
    (Δ : ℕ → C →ₗ[ZMod p] D)
    (hgrade : ∀ j x, Δ j (e x) ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → ((ι → ZMod p) × Ω), (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v})
    (hΔ : ∀ j i c, Δ j (back (p := p) C J y i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p σ j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (z : I → C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (hq : ∀ B : C →ₗ[ZMod p] k, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (hcup : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R →
      q (embed k u) ^ p = q (embed k ((read (fun _ => u)).comp (Δ 0))))
    (hcentral : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R → ∀ v : V, Commute (q (embed k u)) v)
    (inc : A →ₐ[k] V)
    (B : (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k))
    (hB : ∀ f g i c, B f g ((1 + (y i).val) • c) =
      B (f.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p)))
        (g.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p))) c)
    (hprodB : ∀ f g, (∀ c, f (bd c) = 0) → (∀ c, g (bd c) = 0) →
      (∀ c, B f g (bd c) = 0) ∧ q (B f g) = q f * q g)
    (v : Monomial m n → A) (hv : v (∅, 0) = 1)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → v x * v y = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 →
      v x * v y = ((-1 : k)^crossings x.1 y.1) • v (joinWord x y))
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (P : ℕ) (hPp : P+1 = p) (a : Fin n → ℕ) (ha : ∀ i, a i ∈ Finset.Icc 1 P)
    (hsmall : ∀ i, a i < P → v (pureEven m i (a i + 1)) = 0)
    (hunit : (1 : A) ∈ level J bd q inc 0)
    (ho : ∀ i, v ({i}, 0) ∈ level J bd q inc P)
    (he : ∀ i, ∃ d, Even d ∧ inc (v (pureEven m i 1)) ∈
      (fixed (p := p) k J bd (u P (a i)) e deg d).map q)
    (W : Submodule k A)
    (hl : W ⊓ level J bd q inc (u P P) ≤ Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)))
    (hew : ∀ i, v (pureEven m i (P+1)) ∈ W)
    (T : A →ₗ[k] U) (Q : (C → k) →ₗ[k] U)
    (htr : ∀ x (w : C →ₗ[ZMod p] k), (∀ c, w (bd c) = 0) → q w = inc x →
      T x = Q (fun c => w ((∏ i, ∑ j ∈ Finset.range p, (1 + (y i).val)^j) • c))) :
    let F := level J bd q inc
    F ⌊(P : ℝ) * Real.logb 2 (finrank k A : ℝ)⌋₊ = ⊤ ∧
    (T ≠ 0 → 2^(Fintype.card ι) ≤ finrank k A) ∧
    ∃ D : Finset (Monomial m n),
      D.card = finrank k A ∧
      Submodule.span k (v '' (D : Set (Monomial m n))) = ⊤ ∧
      LinearIndependent k (fun x : ↥D => v x.val) ∧
      ∀ x ∈ D, divisors x ⊆ D ∧ (∀ i, x.2 i ≤ a i) ∧
        v x ∈ F (cost P a x) ∧ cost P a x ≤ ⌊(P : ℝ) * Real.logb 2 (finrank k A : ℝ)⌋₊ := by sorry
/-- 4.9, algebraic part. For an odd prime, the first family of letters with the stated cochain data and a nonzero transfer, equality in the dimension bound forces the indicated exponents, multiplication table and filtration. At dimension equality, if every even witness equals P = p−1, the detected word consists of h odd letters and the specified algebra endomorphisms act trivially. -/
theorem equality (hp : Odd p)
    (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (e : Basis ((ι → ZMod p) × Ω) (ZMod p) C)
    (hfree : ∀ i x, back (p := p) C J y i (e x) = e (x.1 - Pi.single i 1, x.2))
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (deg : ((ι → ZMod p) × Ω) → ℕ)
    (tensor : (ZMod p → C) → D)
    (span : Submodule.span (ZMod p) (Set.range fun b : ZMod p → ((ι → ZMod p) × Ω) => tensor (e ∘ b)) = ⊤)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (bd : End R C) (hbd : ∀ c, bd (bd c) = 0) (d σ : End (ZMod p) D)
    (hd : ∀ b : ZMod p → ((ι → ZMod p) × Ω), ∃ ε : ZMod p → ZMod p, d (tensor (e ∘ b)) =
      ∑ j, ε j • tensor (Function.update (e ∘ b) j (bd (e (b j)))))
    (hr : ∀ b : ZMod p → ((ι → ZMod p) × Ω), σ (tensor (e ∘ b)) =
      (-1 : ZMod p)^(deg (b (-1)) * ∑ j ∈ Finset.univ.erase (-1), deg (b j)) •
        tensor (e ∘ (rotation p ((ι → ZMod p) × Ω) b)))
    (g : ι → End (ZMod p) D)
    (hg : ∀ i c, g i (tensor c) = tensor (back (p := p) C J y i ∘ c))
    (Δ : ℕ → C →ₗ[ZMod p] D)
    (hgrade : ∀ j x, Δ j (e x) ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → ((ι → ZMod p) × Ω), (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v})
    (hΔ : ∀ j i c, Δ j (back (p := p) C J y i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p σ j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (z : I → C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] k) →ₗ[k] V)
    (hq : ∀ B : C →ₗ[ZMod p] k, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (hcup : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R →
      q (embed k u) ^ p = q (embed k ((read (fun _ => u)).comp (Δ 0))))
    (hcentral : ∀ n, Even n → ∀ u : C →ₗ[ZMod p] ZMod p, (∀ c, u (bd c) = 0) →
      homogeneous e deg n u R → ∀ v : V, Commute (q (embed k u)) v)
    (inc : A →ₐ[k] V)
    (B : (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k) →ₗ[k] (C →ₗ[ZMod p] k))
    (hB : ∀ f g i c, B f g ((1 + (y i).val) • c) =
      B (f.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p)))
        (g.comp (((1 + (y i).val) • (1 : End R C)).restrictScalars (ZMod p))) c)
    (hprodB : ∀ f g, (∀ c, f (bd c) = 0) → (∀ c, g (bd c) = 0) →
      (∀ c, B f g (bd c) = 0) ∧ q (B f g) = q f * q g)
    (v : Monomial m n → A) (hv : v (∅, 0) = 1)
    (hzero : ∀ x y : Monomial m n, ¬ Disjoint x.1 y.1 → v x * v y = 0)
    (hprod : ∀ x y : Monomial m n, Disjoint x.1 y.1 →
      v x * v y = ((-1 : k)^crossings x.1 y.1) • v (joinWord x y))
    (hgen : Submodule.span k (Set.range v) = ⊤)
    (P : ℕ) (hPp : P+1 = p) (a : Fin n → ℕ) (ha : ∀ i, a i ∈ Finset.Icc 1 P)
    (hsmall : ∀ i, a i < P → v (pureEven m i (a i + 1)) = 0)
    (hunit : (1 : A) ∈ level J bd q inc 0)
    (ho : ∀ i, v ({i}, 0) ∈ level J bd q inc P)
    (he : ∀ i, ∃ d, Even d ∧ inc (v (pureEven m i 1)) ∈
      (fixed (p := p) k J bd (u P (a i)) e deg d).map q)
    (W : Submodule k A)
    (hl : W ⊓ level J bd q inc (u P P) ≤ Submodule.span k (Set.range fun j : Fin n => v (pureEven m j 1)))
    (hew : ∀ i, v (pureEven m i (P+1)) ∈ W)
    (T : A →ₗ[k] U) (Q : (C → k) →ₗ[k] U)
    (htr : ∀ x (w : C →ₗ[ZMod p] k), (∀ c, w (bd c) = 0) → q w = inc x →
      T x = Q (fun c => w ((∏ i, ∑ j ∈ Finset.range p, (1 + (y i).val)^j) • c))) (ht : T ≠ 0) :
    let h := Fintype.card ι
    let F := level J bd q inc
    2^h ≤ finrank k A ∧
    (finrank k A = 2^h →
      ∃ x : Monomial m n, T (v x) ≠ 0 ∧ cost P a x = h * P ∧
        Submodule.span k (v '' (divisors x : Set (Monomial m n))) = ⊤ ∧
        LinearIndependent k (fun z : ↥(divisors x) => v z.val) ∧
        (∀ i, 0 < x.2 i → v (pureEven m i (x.2 i+1)) = 0) ∧
        (∀ y ∈ divisors x, ∀ z ∈ divisors x,
          v y * v z = if Disjoint y.1 z.1 ∧ joinWord y z ∈ divisors x
            then ((-1 : k)^crossings y.1 z.1) • v (joinWord y z) else 0) ∧
        (∀ j, F j = Submodule.span k (v '' {z | z ∈ divisors x ∧ cost P a z ≤ j})) ∧
        ((∀ i, a i = P) → x.2 = 0 ∧ x.1.card = h ∧
          F (P-1) ≤ Submodule.span k ({1} : Set A) ∧
          ∀ (σ : A →ₐ[k] A) (O : Submodule k A), Disjoint O (Submodule.span k ({1} : Set A)) →
            (∀ i, σ (v ({i},0)) - v ({i},0) ∈ O) →
            (∀ z ∈ F P, σ z - z ∈ F (P-1)) →
            ∀ z, σ z = z) ∧
        ∃ t : Fin n → ℕ, x.1.card + ∑ i, t i = h ∧
          (∀ i, x.2 i + 1 = 2 ^ t i) ∧
          (∀ i, 0 < x.2 i →
            0 < t i ∧ a i = x.2 i ∧ 2 ^ t i < P + 1 ∧
            x.2 i * u P (a i) = P * t i ∧ (2 ^ t i - 1) ∣ P * t i)) := by sorry
end RankCriteria.CupApplications

namespace RankCriteria.ReducedPowers
open Module
open MultiBox OrbitOperators SlotMaps DiagonalChange
variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {R C D : Type*} [AddCommGroup D] [Module (ZMod p) D] [CommRing R] [Algebra (ZMod p) R] [CharP R p]
    [AddCommGroup C] [Module (ZMod p) C] [Module R C] [IsScalarTower (ZMod p) R C]
open CochainClass
variable {I : Type*} [Fintype I] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
/-- 5.1, algebraic part. For an odd prime p and the stated free chain model, graded cyclic diagonal, degree projections, finite homology, reduced-power formula and instability, every reduced power preserves the representative filtration up to p minus one. -/
theorem preserve (hp : Odd p) (s : ℕ) (hs : s ≤ p-1)
    (J : Ideal R) (y : ι → J) (hn : ∀ i, (y i).val^p = 0)
    (e : Basis ((ι → ZMod p) × Ω) (ZMod p) C)
    (hfree : ∀ i x, back (p := p) C J y i (e x) = e (x.1 - Pi.single i 1, x.2))
    (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (deg : ((ι → ZMod p) × Ω) → ℕ)
    (tensor : (ZMod p → C) → D)
    (span : Submodule.span (ZMod p) (Set.range fun b : ZMod p → ((ι → ZMod p) × Ω) => tensor (e ∘ b)) = ⊤)
    (read : (ZMod p → C →ₗ[ZMod p] ZMod p) → D →ₗ[ZMod p] ZMod p)
    (hread : ∀ f c, read f (tensor c) = ∏ j, f j (c j))
    (bd : End R C) (hbd : ∀ c, bd (bd c) = 0) (d σ : End (ZMod p) D)
    (hd : ∀ b : ZMod p → ((ι → ZMod p) × Ω), ∃ ε : ZMod p → ZMod p, d (tensor (e ∘ b)) =
      ∑ j, ε j • tensor (Function.update (e ∘ b) j (bd (e (b j)))))
    (hr : ∀ b : ZMod p → ((ι → ZMod p) × Ω), σ (tensor (e ∘ b)) =
      (-1 : ZMod p)^(deg (b (-1)) * ∑ j ∈ Finset.univ.erase (-1), deg (b j)) •
        tensor (e ∘ (rotation p ((ι → ZMod p) × Ω) b)))
    (g : ι → End (ZMod p) D)
    (hg : ∀ i c, g i (tensor c) = tensor (back (p := p) C J y i ∘ c))
    (Δ : ℕ → C →ₗ[ZMod p] D)
    (hgrade : ∀ j x, Δ j (e x) ∈ Submodule.span (ZMod p)
      {v | ∃ b : ZMod p → ((ι → ZMod p) × Ω), (∑ l, deg (b l)) = deg x + j ∧ tensor (e ∘ b) = v})
    (hΔ : ∀ j i c, Δ j (back (p := p) C J y i c) = g i (Δ j c))
    (hc : ∀ c, d (Δ 0 c) = Δ 0 (bd c))
    (hz : ∀ j c, d (Δ (j+1) c) = periodic p σ j (Δ j c) + (-1:ZMod p)^(j+1) • Δ (j+1) (bd c))
    (z : I → C)
    (hh : LinearMap.ker (bd.restrictScalars (ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range z) ⊔ LinearMap.range (bd.restrictScalars (ZMod p)))
    (q : (C →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] V)
    (hq : ∀ B : C →ₗ[ZMod p] ZMod p, q (B.comp (bd.restrictScalars (ZMod p))) = 0)
    (π : ℕ → End R C) (he : ∀ n x, π n (e x) = if deg x = n then e x else 0)
    (hπ : ∀ n c, π n (bd c) = bd (π (n+1) c))
    (P : ℕ → End (ZMod p) V)
    (hunstable : ∀ i n, n < 2*i → ∀ u : C →ₗ[ZMod p] ZMod p,
      (∀ c, u (bd c) = 0) → homogeneous e deg n u R → P i (q u) = 0)
    (hMay : ∀ i n, 2*i ≤ n → ∀ u : C →ₗ[ZMod p] ZMod p,
      (∀ c, u (bd c) = 0) → homogeneous e deg n u R →
      ∃ a : ZMod p, a ≠ 0 ∧ P i (q u) =
        a • q ((read (fun _ => u)).comp (Δ ((n-2*i)*(p-1))))) :
    ∀ i v, v ∈ filtered J bd q s → P i v ∈ filtered J bd q s := by sorry
end RankCriteria.ReducedPowers

namespace RankCriteria.DegreeOne
variable {p h l m n : ℕ}
/-- 5.2, algebraic part. For an odd prime and positive group rank, consecutive matrices over the integral group ring with zero composite give the stated Bockstein filtration bound for a represented cocycle of weight at most s, where s is between zero and h(p−1). -/
theorem beta_filtered (hp : p.Prime) (ho : Odd p) (hh : 0 < h)
    (s : ℕ) (hs : s ≤ h * (p - 1))
    (A : Matrix (Fin m) (Fin l) (R p h))
    (D : Matrix (Fin n) (Fin m) (R p h)) (hDA : D * A = 0)
    (u : C p h m) (v : C p h n) (hu : filtered A s u)
    (hd : D.mulVec u = p • v) :
    filtered D (betaBound p h s) v := by sorry
/-- 5.2, algebraic part. For an odd prime and positive group rank, explicit integral matrices attain the weight bound at every admissible s, including for coefficient lists of entrywise weight at most s with the specified last lift and differential. This is the algebraic sharpness statement. -/
theorem sharp_beta_and_projective_coefficients
    (hp : p.Prime) (ho : Odd p) (hh : 0 < h)
    (s : ℕ) (hs : s ≤ h * (p - 1)) :
    ∃ (D : Matrix (Fin 3) (Fin 3) (R p h)) (u v : C p h 3),
      weightLE s u ∧ D.mulVec u = p • v ∧
      ∀ (i : ℕ) (w z : Fin (p * i + 1) → C p h 3),
        (∀ j, weightLE s (w j)) →
        (∃ a : C p h 3, w (Fin.last (p * i)) = u + p • a) →
        (∀ j, D.mulVec (w j) = p • z j) →
        (∀ t : ℕ, (∀ j, weightLE t (w j)) ↔ s ≤ t) ∧
        (∀ t : ℕ, (∀ j, filtered D t (z j)) ↔ betaBound p h s ≤ t) := by sorry
end RankCriteria.DegreeOne

namespace RankCriteria.QuotientModel
open Module
open Division
variable {k R V ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
variable {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k V] [FiniteDimensional k M]
/-- 8.6. For the given shortening with the divided product identities and q at least dim(V/JV) + 1, the projection identifies the observable quotient with the intrinsic quotient by the annihilator of the ideal power, compatibly with division. -/
theorem identify (J : Ideal R) (y : ι → J) (hy : Ideal.span (Set.range fun i => (y i).val) = J)
    (x : J) (hx : Generates J V x) (hn : IsNilpotent x.val)
    (q : ℕ) (hq : finrank k (V ⧸ (J • (⊤ : Submodule R V))) + 1 ≤ q)
    (ρ : V →ₗ[k] M) (hr : Function.Surjective ρ) (X : End k M)
    (hX : ∀ v, X (ρ v) = ρ (x.val • v))
    (B : ι → End k M) (hc : ∀ i, Commute X (B i)) (f : M →ₗ[k] V)
    (hf : ∀ l : List ι, l.length ≤ q → ∀ v,
      f ((l.map B).prod (ρ v)) =
        (x.val ^ (q-l.length) * (l.map fun i => (y i).val).prod) • v) :
    let N := LinearMap.ker (readings B f)
    ∃ e : T J q V ≃ₗ[k] (M ⧸ N),
      (∀ v, e (proj J q V v) = N.mkQ (ρ v)) ∧
      ∀ (C : J →ₗ[R] End R (T J q V)), Divides J q V x C →
        ∀ i v, e (C (y i) (proj J q V v)) = N.mkQ (B i (ρ v)) := by sorry
end RankCriteria.QuotientModel

namespace RankCriteria.DivisionLaw
open Module
open RankCriteria.Division
variable {R k W : Type*} [CommRing R] [Field k] [Algebra k R]
    [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W] [FiniteDimensional k W]
/-- 8.6. Over a commutative algebra and a finite-dimensional module, for nilpotent generators of the ideal image with the indicated quotient dimension bound, division on the intrinsic quotient is unique, commutes and satisfies the change of generator formulas. -/
theorem division_law (J : Ideal R) (q : ℕ) (x y : J)
    (hx : Generates J W x) (hy : Generates J W y)
    (hnx : IsNilpotent x.val) (hny : IsNilpotent y.val)
    (hq : finrank k (W ⧸ (J • (⊤ : Submodule R W))) + 1 ≤ q) :
    ∃ B C : J →ₗ[R] End R (T J q W),
      Divides J q W x B ∧ Divides J q W y C ∧
      (∀ D : J →ₗ[R] End R (T J q W), Divides J q W x D → D = B) ∧
      B x = 1 ∧ (∀ s r : J, Commute (B s) (B r)) ∧
      ∃ u : (End R (T J q W))ˣ,
        ↑u = B y ∧ ↑(u⁻¹) = C x ∧
        (∀ s : J, C s = (↑(u⁻¹) : End R (T J q W)) * B s) ∧
        output J q W y = (output J q W x).comp (B y ^ q) ∧
        ∀ n : ℕ,
          LinearMap.ker (mulBy (T J q W) (y.val ^ n)) =
            LinearMap.ker (mulBy (T J q W) (x.val ^ n)) ∧
          LinearMap.range (mulBy (T J q W) (y.val ^ n)) =
            LinearMap.range (mulBy (T J q W) (x.val ^ n)) := by sorry
end RankCriteria.DivisionLaw

namespace RankCriteria.WordChange
open Module
open Division
variable {R k V : Type*} [CommRing R] [Field k] [Algebra k R]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V] [FiniteDimensional k V]
/-- 8.7. In the finite-dimensional intrinsic quotient setting with nilpotent generators and the stated quotient dimension bound, division families and a unit exist with the indicated transformation formulas on both word spaces at every length. -/
theorem filtrations (J : Ideal R) (t q : ℕ) (x y : J)
    (hx : Generates J (layer J V t) x) (hy : Generates J (layer J V t) y)
    (hnx : IsNilpotent x.val) (hny : IsNilpotent y.val)
    (hq : finrank k (layer J V t ⧸ (J • (⊤ : Submodule R (layer J V t)))) + 1 ≤ q) :
    let W := layer J V t
    let Q := T J q W
    ∃ (B C : J →ₗ[R] End R Q) (u : (End R Q)ˣ),
      Divides J q W x B ∧ Divides J q W y C ∧ ↑u = B y ∧
      ∀ i : ℕ,
        words (fun s : J => (C s).restrictScalars k) ((input J q V t y).restrictScalars k) i =
          (words (fun s : J => (B s).restrictScalars k) ((input J q V t x).restrictScalars k) i).map
            ((↑(u ^ ((t : ℤ) - i)) : End R Q).restrictScalars k) ∧
        words (fun s : J => ((C s).restrictScalars k).dualMap)
            (LinearMap.range ((output J q W y).restrictScalars k).dualMap) i =
          (words (fun s : J => ((B s).restrictScalars k).dualMap)
            (LinearMap.range ((output J q W x).restrictScalars k).dualMap) i).map
              ((↑(u ^ ((q : ℤ) - i)) : End R Q).restrictScalars k).dualMap := by sorry
end RankCriteria.WordChange

namespace RankCriteria.WeightRange
open Module
open PairCount
variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype α] [DecidableEq α]
/-- 13.1, algebraic part. For a finite alphabet with nonnegative integer weights, square-zero letter action on monomials up to nonzero scalars, bidegree projections and the stated dimension, initial weight and gap bounds, the occupied weights at the specified length are at most 21L+10. For L = 0 this gives ten. -/
theorem bound (v : Finset α → V) (w : α → ℕ) (s L : ℕ)
    (μ : α → End k V) (hz : ∀ i A, i ∈ A → μ i (v A) = 0)
    (hs : ∀ i A, i ∉ A → ∃ r : k, r ≠ 0 ∧ μ i (v A) = r • v (insert i A))
    (π : ℕ × ℕ → End k V)
    (hfix : ∀ A, π (A.card, weight w A) (v A) = v A)
    (hzero : ∀ b A, b ≠ (A.card, weight w A) → π b (v A) = 0)
    (hdim : finrank k V < 4 * 2 ^ s)
    (hsmall : ∃ b ∈ occupied v w s, b ≤ L)
    (hgap : Gaps (occupied v w s) (L+1)) :
    ∀ b ∈ occupied v w s, b ≤ 21*L+10 := by sorry
end RankCriteria.WeightRange

namespace RankCriteria.SingleBlock
open Module
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
/-- 16.1. For commuting operators on a finite-dimensional space with the second nilpotent, either its kernel has dimension at most twice the rank of the first or a single Jordan block splits off with the first operator zero. -/
theorem dichotomy (X Y : End k T) (hc : Commute X Y) (hn : IsNilpotent Y) :
    finrank k (LinearMap.ker Y) ≤ 2 * finrank k (LinearMap.range X) ∨
    ∃ L M : Submodule k T, IsCompl L M ∧ BlockSplit.Single Y L ∧ L ≤ LinearMap.ker X ∧
      LinearMap.range X ≤ M ∧ L ≤ L.comap Y ∧ M ≤ M.comap Y := by sorry
end RankCriteria.SingleBlock

namespace RankCriteria.Indecomposable
open Module
universe u
variable {k : Type*} [Field k]
/-- 16.3. In odd finite dimension over any field, a commuting indecomposable pair with all quadratic products zero forces any two nilpotents commuting with both members to have zero product. -/
theorem square {T : Type u} [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (X Y : End k T) (hc : Commute X Y) (hxx : X * X = 0) (hxy : X * Y = 0) (hyy : Y * Y = 0)
    (hod : Odd (finrank k T))
    (hi : ∀ L M : Submodule k T, IsCompl L M →
      L ≤ L.comap X → L ≤ L.comap Y → M ≤ M.comap X → M ≤ M.comap Y → L = ⊥ ∨ M = ⊥)
    (A B : End k T) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (hax : Commute A X) (hay : Commute A Y) (hbx : Commute B X) (hby : Commute B Y) :
    A * B = 0 := by sorry
end RankCriteria.Indecomposable

namespace RankCriteria.Kernel
open Module
variable {k T D : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]
/-- 18.1, algebraic part. On a finite-dimensional space over an algebraically closed field of prime characteristic, a zero product in both orders and a difference of commutators equal to the identity imply divisibility of dimension, a rank sum bound and a multiplicity bound for the full spectral operator. -/
theorem dimension (x z K Y : End k T)
    (hxz : x * z = 0) (hzx : z * x = 0)
    (hm : x * K - K * x - (z * Y - Y * z) = 1) :
    p ∣ finrank k T ∧
    finrank k T ≤ finrank k (LinearMap.range x) +
      finrank k (LinearMap.range z) + finrank k T / p ∧
    ∀ a, finrank k ((x * K + Y * z).maxGenEigenspace a) ≤ finrank k T / p := by sorry
/-- 18.3. On a finite-dimensional space over an algebraically closed field of prime characteristic, for a commuting nilpotent action with scalar mixed equations and a normalized zero-product pair, words in the contraction kernel of length at least dim T divided by p annihilate the image of the first operator. -/
theorem kills_image (X Y : D → End k T) (η : D → D → k) (u v : D)
    (hcomm : ∀ a b, Commute (X a) (X b))
    (hnil : ∀ a, IsNilpotent (X a))
    (hm : ∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (hd : η u v = 1) (hz : X u * X v = 0)
    (l : List {a : D // η a v = 0}) (hl : finrank k T / p ≤ l.length) :
    (l.map fun a => X a.val).prod * X u = 0 := by sorry
end RankCriteria.Kernel

namespace RankCriteria.JointBounds
open Module
variable {k T : Type*} [Field k] [IsAlgClosed k] [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (p : ℕ) [Fact p.Prime] [CharP k p]
/-- 18.2, algebraic part. On a finite-dimensional space over an algebraically closed field of prime characteristic, the zero products in both orders and the normalized commutator equation bound the combined multiplicity on the image and quotient by the dimension divided by the characteristic. -/
theorem multiplicities (x z K Y : End k T)
    (hxz : x * z = 0) (hzx : z * x = 0)
    (hm : x * K - K * x - (z * Y - Y * z) = 1) (a : k) :
    (QuotientSpectrum.inside x K).charpoly.rootMultiplicity a +
    ((QuotientSpectrum.toQuotient x Y).comp
      (QuotientSpectrum.fromQuotient x z hxz hzx)).charpoly.rootMultiplicity a ≤
    finrank k T / p := by sorry
end RankCriteria.JointBounds

namespace RankCriteria.SharpPair
open Module
open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]
/-- 18.5. For spaces S and A of bilinear forms on a finite-dimensional space, every pair annihilated by all forms in S is annihilated by all forms in A if and only if Au is contained in Su for every vector u. -/
theorem inclusion (S A : Submodule k (D →ₗ[k] Dual k D)) :
    pairs S A ↔ ∀ u, values A u ≤ values S u := by sorry
end RankCriteria.SharpPair

namespace RankCriteria.SharpDimension
open Module
open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]
/-- 18.5. For alternating forms on a finite-dimensional space, the codimension of the common radical equals the dimension of the span of the evaluation spaces. -/
theorem support (A : Submodule k (D →ₗ[k] Dual k D)) (ha : ∀ B ∈ A, ∀ x, B x x = 0) :
    dimension A = finrank k ↥(⨆ x, values A x) := by sorry
end RankCriteria.SharpDimension

namespace RankCriteria.SharpSupport
open Module
open SharpData
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D] [FiniteDimensional k D]
/-- 18.5. Over an infinite field of characteristic different from two, for symmetric and nonzero alternating families on a finite-dimensional space satisfying the pair condition, the largest symmetric evaluation rank b is at least two, the support has dimension at most floor((b+1)²/4), and a subspace of codimension b−1 is isotropic for every form of the alternating family. -/
theorem bound [Infinite k] (h2 : (2 : k) ≠ 0) (S A : Submodule k (D →ₗ[k] Dual k D))
    (hs : ∀ B ∈ S, ∀ x y, B x y = B y x)
    (ha : ∀ B ∈ A, ∀ x, B x x = 0)
    (hne : A ≠ ⊥) (hp : pairs S A)
    (b : ℕ) (hb : ∀ x, finrank k (values S x) ≤ b)
    (hb' : ∃ x, finrank k (values S x) = b) :
    2 ≤ b ∧ dimension A ≤ (b+1)^2/4 ∧
    ∃ H : Submodule k D, finrank k D + 1 = finrank k H + b ∧
      ∀ B ∈ A, ∀ y ∈ H, ∀ z ∈ H, B y z = 0 := by sorry
end RankCriteria.SharpSupport

namespace RankCriteria.SharpAttain
open Module
open SharpData
/-- 18.5. For every integer b at least two and every field of characteristic different from two, there are symmetric and nonzero alternating families satisfying the pair condition with largest symmetric evaluation rank b and support dimension floor((b+1)²/4). -/
theorem sharp (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) (b : ℕ) (hb : 2 ≤ b) :
    let U := Fin ((b+1)/2) → k
    let W := Fin (b/2) → k
    let D := U × (U →ₗ[k] W)
    ∃ S A : Submodule k (D →ₗ[k] Dual k D),
      (∀ f ∈ S, ∀ x y, f x y = f y x) ∧ (∀ f ∈ A, ∀ x, f x x = 0) ∧
      A ≠ ⊥ ∧ pairs S A ∧ dimension A = (b+1)^2/4 ∧
      (∀ x, finrank k (values S x) ≤ b) ∧ ∃ x, finrank k (values S x) = b := by sorry
end RankCriteria.SharpAttain

namespace RankCriteria.Vanishing
open Module
variable {k T D : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    (p : ℕ) [Fact p.Prime] [CharP k p]
/-- 18.6. For commuting nilpotents on a finite-dimensional space over an algebraically closed field of characteristic p with the scalar mixed equations, the kernel of a nonzero contraction at an annihilating direction gives the product bound. Two independent contractions at annihilating directions and q = dim T / p less than p give vanishing of the (q+1)st power. -/
theorem products (X : D →ₗ[k] End k T)
    (hc : ∀ a b, Commute (X a) (X b)) (hn : ∀ a, IsNilpotent (X a))
    (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (hm : ∀ η ∈ A, ∃ Y : D → End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T)) :
    let q := finrank k T / p
    (∀ η ∈ A, ∀ v : Radical.annihilator X, η.flip v ≠ 0 →
      ∀ l : List {a : D // η a v = 0}, q ≤ l.length →
        ∀ B ∈ Words.generated X, (l.map fun a => X a.val).prod * B = 0) ∧
    (2 ≤ finrank k (ZeroProducts.support X A) → q < p →
      Words.generated X ^ (q+1) = ⊥) := by sorry
end RankCriteria.Vanishing

namespace RankCriteria.Connecting
open Module
variable {k E C P S : Type*} [Field k] [AddCommGroup E] [Module k E]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P] [AddCommGroup S] [Module k S]
variable {N T ι : Type*} [AddCommGroup N] [Module k N] [AddCommGroup T] [Module k T]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype ι] [DecidableEq ι]
open RankCriteria.LogAction RankCriteria.Evaluation
/-- 18.9, algebraic part. From the given cochain actions, products and degree-zero primitives, the mixed coboundary equations on the top summand hold. When each generator difference has zero (p−1)st power, the logarithmic section satisfies the scalar mixed equations. -/
theorem section_mixed (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
    (a : E →ₗ[k] C) (b : P →ₗ[k] S) (d : S →ₗ[k] N)
    (U : E →ₗ[k] P →ₗ[k] P) (V : E →ₗ[k] S →ₗ[k] S) (W : C →ₗ[k] P →ₗ[k] S)
    (Z : C →ₗ[k] S →ₗ[k] N) (hU : ∀ x y, b (U x y) = W (a x) y + V x (b y))
    (G : ι → End k E) (J : ι → End k C) (L₀ : ι → End k P) (M : ι → End k S)
    (R : ι → End k N)
    (hm : ∀ i j f, M i (M j f) = M j (M i f))
    (hb : ∀ i v, b (L₀ i v) = M i (b v))
    (hd : ∀ i v, d (M i v) = R i (d v))
    (hV : ∀ i x y, M i (V x y) = V (G i x) (M i y))
    (hW : ∀ i x y, M i (W x y) = W (J i x) (L₀ i y))
    (hZ : ∀ i x y, R i (Z x y) = Z (J i x) (M i y))
    (hdV : ∀ x y, d y = 0 → d (V x y) = Z (a x) y)
    (e : E) (he : ∀ w, V e w = w)
    (f : S) (hf : d f = 0) (hf' : ∀ i, M i f - f ∈ LinearMap.range b)
    (π : S →ₗ[k] End k T) (hπ : ∀ y, π (b y) = 0) (hπf : π f = 1)
    (hπg : ∀ i w, d w = 0 → π (M i w) = (g i).val * π w * (g i).inv)
    (η : (ι → k) →ₗ[k] (ι → k) →ₗ[k] k)
    (z : C) (hdW : ∀ y, d (W z y) = -Z z (b y))
    (hprev : ∀ w, b w = 0 → W z w ∈ LinearMap.range b)
    (htop : Z z f ∈ LinearMap.range d)
    (u : ι → E) (hu : ∀ i, a (u i) = J i z - z)
    (hη : ∀ i j, G i (u j) - u j - (G j (u i) - u i) = η (Pi.single i 1) (Pi.single j 1) • e) :
    (∃ H : ι → End k T, ∀ i j, diff (g i) (H j) - diff (g j) (H i) =
      η (Pi.single i 1) (Pi.single j 1) • (1 : End k T)) ∧
    ((∀ i, ((g i).val - 1) ^ (p-1) = 0) →
    let X := LogSection.sectionMap p g
    (∀ x y, Commute (X x) (X y)) ∧ ∃ Y : (ι → k) →ₗ[k] End k T, ∀ x y,
      X x * Y y - Y y * X x - (X y * Y x - Y x * X y) = η x y • (1 : End k T)) := by sorry
variable [IsAlgClosed k] [FiniteDimensional k T]
/-- 19.9, algebraic part. Fix a finite-dimensional summand over an algebraically closed field of characteristic p. Given the cochain and product data for each form, commuting generators whose differences from the identity have zero (p−1)st powers and the stated square and complement conditions, an invertible induced member yields the indicated divisibility. -/
theorem divisibility (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
    (hn : ∀ i, ((g i).val - 1) ^ (p-1) = 0)
    (a : E →ₗ[k] C) (b : P →ₗ[k] S) (d : S →ₗ[k] N)
    (U : E →ₗ[k] P →ₗ[k] P) (V : E →ₗ[k] S →ₗ[k] S) (W : C →ₗ[k] P →ₗ[k] S)
    (Z : C →ₗ[k] S →ₗ[k] N) (hU : ∀ x y, b (U x y) = W (a x) y + V x (b y))
    (G : ι → End k E) (J : ι → End k C) (L₀ : ι → End k P) (M : ι → End k S)
    (R : ι → End k N)
    (hm : ∀ i j f, M i (M j f) = M j (M i f))
    (hb : ∀ i v, b (L₀ i v) = M i (b v))
    (hd : ∀ i v, d (M i v) = R i (d v))
    (hV : ∀ i x y, M i (V x y) = V (G i x) (M i y))
    (hW : ∀ i x y, M i (W x y) = W (J i x) (L₀ i y))
    (hZ : ∀ i x y, R i (Z x y) = Z (J i x) (M i y))
    (hdV : ∀ x y, d y = 0 → d (V x y) = Z (a x) y)
    (e : E) (he : ∀ w, V e w = w)
    (f : S) (hf : d f = 0) (hf' : ∀ i, M i f - f ∈ LinearMap.range b)
    (π : S →ₗ[k] End k T) (hπ : ∀ y, π (b y) = 0) (hπf : π f = 1)
    (hπg : ∀ i w, d w = 0 → π (M i w) = (g i).val * π w * (g i).inv)
    (forms : Submodule k ((ι → k) →ₗ[k] (ι → k) →ₗ[k] k))
    (hdata : ∀ η ∈ forms, ∃ z : C, (∀ y, d (W z y) = -Z z (b y)) ∧
      (∀ w, b w = 0 → W z w ∈ LinearMap.range b) ∧ Z z f ∈ LinearMap.range d ∧
      ∃ u : ι → E, (∀ i, a (u i) = J i z - z) ∧
      ∀ i j, G i (u j) - u j - (G j (u i) - u i) =
        η (Pi.single i 1) (Pi.single j 1) • e)
    (u : ι → k) (L : Submodule k (ι → k)) :
    let X := LogSection.sectionMap p g
    X u * X u ≠ 0 → Disjoint L (Complement.undetected forms u) →
    L ⊔ (LinearMap.ker (productMap X u) ⊓ Complement.undetected forms u) =
        LinearMap.ker (productMap X u) →
    ∀ Z' : L →ₗ[k] (T ⧸ LinearMap.range (X u)) →ₗ[k] LinearMap.ker (X u),
      (∀ v : L, ∀ t : T, (Z' v ((LinearMap.range (X u)).mkQ t)).val = X v t) →
      (∃ v, Function.Bijective (Z' v)) →
      p ^ (finrank k ↥(componentsAt X u ⊔ forms.map (evalForms u)) -
        finrank k (componentsAt X u) - 1) ∣ finrank k (T ⧸ LinearMap.range (X u)) := by sorry
end RankCriteria.Connecting

namespace RankCriteria.ConnectingMinors
open Module
variable {k E C P S : Type*} [Field k] [AddCommGroup E] [Module k E]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P] [AddCommGroup S] [Module k S]
variable {N T ι : Type*} [AddCommGroup N] [Module k N] [AddCommGroup T] [Module k T]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype ι] [DecidableEq ι]
open RankCriteria.LogAction RankCriteria.Evaluation
variable [IsAlgClosed k] [FiniteDimensional k T]
open MinorEntry MvPolynomial
/-- 19.7, algebraic part. Fix a finite-dimensional summand over an algebraically closed field of characteristic p. Given the cochain inputs and complement, commuting generators with (g_i−1)^(p−1) = 0 and a logarithmic direction with nonzero square and zero (p−1)st power, the induced maps satisfy the triple relations. The stated minors span homogeneous polynomials and nonzero members have maximal rank if the maximum is below p. An invertible member gives p^(a−1) ≤ m² and gives p dividing m if a ≥ 2, for a the complement dimension and m the quotient dimension. -/
theorem minors (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
    (hn : ∀ i, ((g i).val - 1) ^ (p-1) = 0)
    (a : E →ₗ[k] C) (b : P →ₗ[k] S) (d : S →ₗ[k] N)
    (U : E →ₗ[k] P →ₗ[k] P) (V : E →ₗ[k] S →ₗ[k] S) (W : C →ₗ[k] P →ₗ[k] S)
    (Z : C →ₗ[k] S →ₗ[k] N) (hU : ∀ x y, b (U x y) = W (a x) y + V x (b y))
    (G : ι → End k E) (J : ι → End k C) (L₀ : ι → End k P) (M : ι → End k S)
    (R : ι → End k N)
    (hm : ∀ i j f, M i (M j f) = M j (M i f))
    (hb : ∀ i v, b (L₀ i v) = M i (b v))
    (hd : ∀ i v, d (M i v) = R i (d v))
    (hV : ∀ i x y, M i (V x y) = V (G i x) (M i y))
    (hW : ∀ i x y, M i (W x y) = W (J i x) (L₀ i y))
    (hZ : ∀ i x y, R i (Z x y) = Z (J i x) (M i y))
    (hdV : ∀ x y, d y = 0 → d (V x y) = Z (a x) y)
    (e : E) (he : ∀ w, V e w = w)
    (f : S) (hf : d f = 0) (hf' : ∀ i, M i f - f ∈ LinearMap.range b)
    (π : S →ₗ[k] End k T) (hπ : ∀ y, π (b y) = 0) (hπf : π f = 1)
    (hπg : ∀ i w, d w = 0 → π (M i w) = (g i).val * π w * (g i).inv)
    (forms : Submodule k ((ι → k) →ₗ[k] (ι → k) →ₗ[k] k))
    (hdata : ∀ η ∈ forms, ∃ z : C, (∀ y, d (W z y) = -Z z (b y)) ∧
      (∀ w, b w = 0 → W z w ∈ LinearMap.range b) ∧ Z z f ∈ LinearMap.range d ∧
      ∃ u : ι → E, (∀ i, a (u i) = J i z - z) ∧
      ∀ i j, G i (u j) - u j - (G j (u i) - u i) =
        η (Pi.single i 1) (Pi.single j 1) • e)
    (u : ι → k) (L : Submodule k (ι → k)) :
    let X := LogSection.sectionMap p g
    X u * X u ≠ 0 → X u ^ (p-1) = 0 →
    Disjoint L (Complement.undetected forms u) →
    L ⊔ (LinearMap.ker (productMap X u) ⊓ Complement.undetected forms u) =
        LinearMap.ker (productMap X u) →
    ∀ F : L →ₗ[k] (T ⧸ LinearMap.range (X u)) →ₗ[k] LinearMap.ker (X u),
      (∀ v : L, ∀ t : T, (F v ((LinearMap.range (X u)).mkQ t)).val = X v t) →
      (∀ φ : Dual k L, ∃ B : LinearMap.ker (X u) →ₗ[k] T ⧸ LinearMap.range (X u), ∀ v w,
        (F w).comp (B.comp (F v)) - (F v).comp (B.comp (F w)) = φ v • F w - φ w • F v) ∧
      (let A := fun i => LinearMap.toMatrix
          (Module.finBasis k (T ⧸ LinearMap.range (X u))) (Module.finBasis k (LinearMap.ker (X u)))
          (F (Module.finBasis k L i))
       (∀ r : ℕ, 0 < r → r < p → (∃ y, r ≤ (pencil A y).rank) →
          MinorSpan.minors A r = homogeneousSubmodule _ k r) ∧
        ∀ y, (pencil A y).rank < p → ∀ v, v ≠ 0 → (pencil A y).rank ≤ (pencil A v).rank) ∧
      ((∃ v, Function.Bijective (F v)) →
        let m := finrank k (T ⧸ LinearMap.range (X u))
        p ^ (finrank k L - 1) ≤ m^2 ∧ (2 ≤ finrank k L → p ∣ m)) := by sorry
end RankCriteria.ConnectingMinors

namespace RankCriteria.OperatorDivisibility
open Module
universe v
variable {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
/-- 19.8. Over an algebraically closed field of prime characteristic, n operator pairs with the indicated Kronecker commutators and the left annihilation identities force divisibility of the space dimension by p to the power n. -/
theorem operator_divisibility (n : ℕ) :
    ∀ (T : Type v) [AddCommGroup T] [Module k T] [FiniteDimensional k T]
      (H V : Fin n → End k T),
      (∀ i j, H i * V j - V j * H i = if i = j then 1 else 0) →
      (∀ i j l, H i * (V j * V l - V l * V j) = 0) →
      p ^ n ∣ finrank k T := by sorry
end RankCriteria.OperatorDivisibility

namespace RankCriteria.ConnectingRank
open Module
variable {k E C P S : Type*} [Field k] [AddCommGroup E] [Module k E]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P] [AddCommGroup S] [Module k S]
variable {N T ι : Type*} [AddCommGroup N] [Module k N] [AddCommGroup T] [Module k T]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype ι] [DecidableEq ι]
open RankCriteria.LogAction RankCriteria.Evaluation
variable [IsAlgClosed k] [FiniteDimensional k T]
/-- 19.10, algebraic part. Fix a finite-dimensional summand over an algebraically closed field of characteristic p. Given the cochain data and complement, commuting generators with (g_i−1)^(p−1) = 0 and a logarithmic direction with nonzero square and zero (p−1)st power, the exceptional dimension is at most floor(N/p) + 1 for summand dimension N. -/
theorem bound (g : ι → (End k T)ˣ) (hc : ∀ i j, Commute (g i).val (g j).val)
    (hn : ∀ i, ((g i).val - 1) ^ (p-1) = 0)
    (a : E →ₗ[k] C) (b : P →ₗ[k] S) (d : S →ₗ[k] N)
    (U : E →ₗ[k] P →ₗ[k] P) (V : E →ₗ[k] S →ₗ[k] S) (W : C →ₗ[k] P →ₗ[k] S)
    (Z : C →ₗ[k] S →ₗ[k] N) (hU : ∀ x y, b (U x y) = W (a x) y + V x (b y))
    (G : ι → End k E) (J : ι → End k C) (L₀ : ι → End k P) (M : ι → End k S)
    (R : ι → End k N)
    (hm : ∀ i j f, M i (M j f) = M j (M i f))
    (hb : ∀ i v, b (L₀ i v) = M i (b v))
    (hd : ∀ i v, d (M i v) = R i (d v))
    (hV : ∀ i x y, M i (V x y) = V (G i x) (M i y))
    (hW : ∀ i x y, M i (W x y) = W (J i x) (L₀ i y))
    (hZ : ∀ i x y, R i (Z x y) = Z (J i x) (M i y))
    (hdV : ∀ x y, d y = 0 → d (V x y) = Z (a x) y)
    (e : E) (he : ∀ w, V e w = w)
    (f : S) (hf : d f = 0) (hf' : ∀ i, M i f - f ∈ LinearMap.range b)
    (π : S →ₗ[k] End k T) (hπ : ∀ y, π (b y) = 0) (hπf : π f = 1)
    (hπg : ∀ i w, d w = 0 → π (M i w) = (g i).val * π w * (g i).inv)
    (forms : Submodule k ((ι → k) →ₗ[k] (ι → k) →ₗ[k] k))
    (hdata : ∀ η ∈ forms, ∃ z : C, (∀ y, d (W z y) = -Z z (b y)) ∧
      (∀ w, b w = 0 → W z w ∈ LinearMap.range b) ∧ Z z f ∈ LinearMap.range d ∧
      ∃ u : ι → E, (∀ i, a (u i) = J i z - z) ∧
      ∀ i j, G i (u j) - u j - (G j (u i) - u i) =
        η (Pi.single i 1) (Pi.single j 1) • e)
    (u : ι → k) (L : Submodule k (ι → k)) :
    let X := LogSection.sectionMap p g
    X u * X u ≠ 0 → X u ^ (p-1) = 0 →
    Disjoint L (Complement.undetected forms u) →
    L ⊔ (LinearMap.ker (productMap X u) ⊓ Complement.undetected forms u) =
        LinearMap.ker (productMap X u) →
    finrank k L = finrank k ↥(componentsAt X u ⊔ forms.map (evalForms u)) -
      finrank k (componentsAt X u) ∧
    finrank k L ≤ finrank k T / p + 1 := by sorry
end RankCriteria.ConnectingRank

namespace RankCriteria.Relations
universe u v w z
variable {k : Type u} [Field k]
variable {D : Type v} [AddCommGroup D] [Module k D]
variable {T : Type w} [AddCommGroup T] [Module k T]
variable {ι : Type z}
/-- 20.1. For commuting operators with scalar mixed equations, every quadratic relation implements the specified commutator and preserves the component space. -/
theorem relation_main [Fintype ι]
    (X Y : D →ₗ[k] Module.End k T) (η : D →ₗ[k] D →ₗ[k] k)
    (hc : ∀ u v, Commute (X u) (X v)) (hm : Mixed X Y η)
    (a b : ι → D) (hq : (∑ i, X (a i) * X (b i)) = 0) :
    (∀ w, commutator (implementer X Y a b) (X w) = X (relationMap η a b w)) ∧
    ∀ S ∈ components X,
      (fun w t => S (relationMap η a b w) t + S w (relationMap η a b t)) ∈
        components X := by sorry
/-- 20.1. For a commuting linear family, an implemented generator map induces a homogeneous derivation on its polynomial presentation preserving the full ideal of relations. -/
theorem symmetric_lift (B : Module.Basis ι k D)
    (X : D →ₗ[k] Module.End k T) (hc : ∀ u v, Commute (X u) (X v))
    (d : Module.End k D) (P : Module.End k T)
    (hp : ∀ w, commutator P (X w) = X (d w)) :
    ∃ (ev : MvPolynomial ι k →ₐ[k] Module.End k T)
      (δ : Derivation k (MvPolynomial ι k) (MvPolynomial ι k)),
      (∀ w, ev (linearVar B w) = X w) ∧
      (∀ w, δ (linearVar B w) = linearVar B (d w)) ∧
      (∀ f, ev (δ f) = commutator P (ev f)) ∧
      (∀ f, ev f = 0 → ev (δ f) = 0) ∧
      ∀ (n : ℕ) (f : MvPolynomial ι k),
        f.IsHomogeneous n → (δ f).IsHomogeneous n := by sorry
/-- 20.1. For an implemented generator map, the commutator obeys the product rule and induces linear actions on powers of the nonunital algebra generated by X and their successive quotients. -/
theorem graded_action (X : D →ₗ[k] Module.End k T)
    (d : Module.End k D) (P : Module.End k T)
    (hp : ∀ w, commutator P (X w) = X (d w)) :
    (∀ A B, commutator P (A * B) =
      commutator P A * B + A * commutator P B) ∧
    ∀ n : ℕ, ∃ δ : Module.End k ↥(augPower X n),
      (∀ A, (δ A).val = commutator P A.val) ∧
      ∃ g : Module.End k (↥(augPower X n) ⧸ nextLayer X n),
        ∀ A, g ((nextLayer X n).mkQ A) = (nextLayer X n).mkQ (δ A) := by sorry
/-- 20.2. For commuting operators with scalar mixed equations, a vanishing product implies the symmetric product identity for every scalar component. -/
theorem relation_dual (X Y : D →ₗ[k] Module.End k T) (η : D →ₗ[k] D →ₗ[k] k)
    (hc : ∀ u v, Commute (X u) (X v)) (hm : Mixed X Y η)
    (u y : D) (huy : X u * X y = 0) (S : D → D → k) (hs : S ∈ components X) :
    symPair (S u) (η y) + symPair (S y) (η u) ∈ components X := by sorry
end RankCriteria.Relations

namespace RankCriteria.Strict
open Module
open Evaluation
variable {k D T : Type*} [Field k] [Infinite k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
/-- 20.4. Over an infinite field of characteristic different from two and three, for a commuting action with alternating scalar mixed equations, strict growth at a maximal symmetric evaluation identifies its annihilator with the common product annihilator. -/
theorem strict (X : D →ₗ[k] End k T) (A : Submodule k (D →ₗ[k] D →ₗ[k] k))
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    (hc : ∀ a b, Commute (X a) (X b))
    (ha : ∀ η ∈ A, ∀ a, η a a = 0)
    (hm : ∀ η ∈ A, ∃ Y : D →ₗ[k] End k T, ∀ a b,
      X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (u : D) (hmax : ∀ b, finrank k (componentsAt X b) ≤ finrank k (componentsAt X u))
    (hg : finrank k (componentsAt X u) < finrank k ↥(componentsAt X u ⊔ A.map (evalForms u))) :
    ∀ y, (∀ f ∈ componentsAt X u, f y = 0) ↔ ∀ b, X y * X b = 0 := by sorry
end RankCriteria.Strict

namespace RankCriteria.FullSpectrum
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
  [FiniteDimensional k T]
/-- 20.5. In prime characteristic, the zero products in both orders and the specified mixed commutator identity imply invariance of algebraic multiplicity under translation by the prime field. -/
theorem fullSpectrum {p : ℕ} [Fact p.Prime] [CharP k p]
    (x z K Y : Module.End k T)
    (hxz : x * z = 0) (hzx : z * x = 0)
    (hcomm : (x * K - K * x) - (z * Y - Y * z) = 1)
    (a : k) (t : ZMod p) :
    Polynomial.rootMultiplicity a (LinearMap.charpoly (x * K + Y * z)) =
      Polynomial.rootMultiplicity (a + (t.val : k))
        (LinearMap.charpoly (x * K + Y * z)) := by sorry
end RankCriteria.FullSpectrum

namespace RankCriteria.Iteration
open Module
universe v
variable {k D : Type*} [Field k] {n : ℕ}
variable {T : Type v} [AddCommGroup T] [Module k T]
variable [FiniteDimensional k T]
variable [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
/-- 20.8. Over an algebraically closed field of prime characteristic, commuting operators with scalar mixed equations and n normalized orthogonal pairs with zero products give divisibility by p to the power n. A further detected pair in the common orthogonal complement gives one more factor. -/
theorem pairs (X Y : D → End k T) (η : D → D → k) (u w : Fin n → D)
    (hc : ∀ a b, Commute (X a) (X b))
    (hm : ∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (hpairs : Planes η u w) (hz : ∀ i, X (u i) * X (w i) = 0) :
    p ^ n ∣ finrank k T ∧ (Extra X η u w → p ^ (n + 1) ∣ finrank k T) := by sorry
end RankCriteria.Iteration

namespace RankCriteria.Radical
open Module
variable {k D T : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (p : ℕ) [Fact p.Prime] [CharP k p]
/-- 20.9. Over an algebraically closed field of prime characteristic, commuting operators with alternating scalar mixed equations and a nonzero square give divisibility by p to the dimension of the contraction image of the common annihilator. Rank greater than twice this dimension gives another factor. -/
theorem radical_divisibility (X : D →ₗ[k] End k T) (Y : D → End k T)
    (η : D →ₗ[k] D →ₗ[k] k) (ha : ∀ a, η a a = 0)
    (hc : ∀ a b, Commute (X a) (X b))
    (hm : ∀ a b, X a * Y b - Y b * X a - (X b * Y a - Y a * X b) = η a b • (1 : End k T))
    (hsq : ∃ a, X a * X a ≠ 0) :
    let t := finrank k ((annihilator X).map η)
    p ^ t ∣ finrank k T ∧
      (2 * t < finrank k (LinearMap.range η) → p ^ (t + 1) ∣ finrank k T) := by sorry
end RankCriteria.Radical

namespace RankCriteria.FourRank
open Module
open Planes
variable {k X Y V W : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k V] [FiniteDimensional k W]
/-- 21.3. For a four-tensor on finite-dimensional spaces over an infinite field, the rank for one grouping into pairs is at most the product of the other two ranks. -/
theorem inequality [Infinite k] (F : X →ₗ[k] Y →ₗ[k] V →ₗ[k] W) :
    width F ≤ width (side F) * width (side F.flip) := by sorry
end RankCriteria.FourRank

namespace RankCriteria.LayerBounds
open Module
open LayerDimensions
variable {R : Type*} [CommRing R]
/-- 21.7. For a faithful finite-dimensional module over a finite-dimensional commutative algebra over an infinite field, with I^r nonzero and I^(r+1) zero, the interval products bound each power dimension. Summing yields the rounded estimate with remainder and both top-layer inequalities. -/
theorem estimate (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R] [Infinite k]
    (T : Type*) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]
    (I : Ideal R) (r : ℕ) (hr : I^r ≠ ⊥) (hz : I^(r+1) = ⊥) :
    let t := widths k I (⊤ : Submodule R T)
    let e := fun l => finrank k ↥(I^l)
    let b := fun l i => ∑ a ∈ Finset.range (r+1-l), t (i+a)
    (∀ l ≤ r, (∀ i ≤ l, e l ≤ b l i * b l (l-i)) ∧
      ∀ q ρ : ℕ, r+1 = q*(r+1-l) + ρ → ρ < r+1-l →
        q * ⌈2 * Real.sqrt (e l)⌉₊ + 2*ρ ≤ 2 * finrank k T) ∧
    (∀ i ≤ r, e r ≤ t i * t (r-i)) ∧
    ((r+1 : ℕ) : ℝ) * Real.sqrt (e r) ≤ finrank k T := by sorry
end RankCriteria.LayerBounds

namespace RankCriteria.PolySegment
open Module
open LayerDimensions Planes
variable {R : Type*} [CommRing R]
/-- 21.8. In the faithful finite-dimensional module setting over an infinite field, if all degree-r monomials on the indicated generators are independent and I^(r+1) vanishes, each product of two layer dimensions has the stated binomial lower bound. This gives the square bound on total dimension. -/
theorem estimate (k : Type*) [Field k] [Algebra k R] [FiniteDimensional k R] [Infinite k]
    (T : Type*) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    [FiniteDimensional k T] [FaithfulSMul R T]
    {c : ℕ} (I : Ideal R) (r : ℕ) (hr : I^r ≠ ⊥) (hz : I^(r+1) = ⊥)
    (z : Fin (c+1) → I)
    (htop : LinearIndependent k (fun b : Sym (Fin (c+1)) r => PolyImage.mon z b)) :
    let t := widths k I (⊤ : Submodule R T)
    (∀ a ≤ r, ∀ b ≤ r,
      let i := min (a+b) (r+r-(a+b))
      (c+i).choose i ≤ t a * t b) ∧
    (r+1)^2 * (c+r).choose r ≤ (finrank k T)^2 := by sorry
end RankCriteria.PolySegment

namespace RankCriteria.Joint
open Module
variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
variable [FiniteDimensional k T]
/-- 22.1. On a finite-dimensional space, joint evaluation at a vector and a covector on any commuting operator subspace has rank at most the space dimension. -/
theorem joint_finrank_le (A : Submodule k (Module.End k T))
    (hcomm : ∀ a b : A, Commute a.val b.val) (t : T) (φ : Dual k T) :
    finrank k (LinearMap.range (joint A t φ)) ≤ finrank k T := by sorry
/-- 22.1. Over an infinite field and for a nonzero commuting operator subspace on a finite-dimensional space, joint evaluation satisfies the stated lower bounds on a nonempty principal open set of vector and covector pairs. -/
theorem joint_finrank_generic_lower [Infinite k]
    (F : Submodule k (Module.End k T)) (hF : F ≠ ⊥) :
    ∃ (t₀ : T) (φ₀ : Dual k T) (p : MvPolynomial (Dual k (T × Dual k T)) k),
      (∀ b : T, finrank k (LinearMap.range (evalVec F b)) ≤
        finrank k (LinearMap.range (evalVec F t₀))) ∧
      pairEval t₀ φ₀ p ≠ 0 ∧
      let ℓ : ℝ := finrank k (LinearMap.range (evalVec F t₀))
      let e : ℝ := finrank k F
      0 < ℓ ∧
      2 * Real.sqrt e - 1 ≤ ℓ + e / ℓ - 1 ∧
      ∀ (t : T) (φ : Dual k T), pairEval t φ p ≠ 0 →
        ℓ + e / ℓ - 1 ≤ (finrank k (LinearMap.range (joint F t φ)) : ℝ) := by sorry
end RankCriteria.Joint

namespace RankCriteria.StringTheorem
open Module
open Joint StringKernel
variable {k T L : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L] [Infinite k]
/-- 22.2. For the given commuting action with p not dividing the maximal block length, suppose every common direct summand of every detected pair has dimension divisible by p. The kernel of joint evaluation lies in the common radical at each admissible pair. The improved support bound applies to nonzero subspaces of the image of X whose preimage is contained in the common radical. -/
theorem bounds (X : L →ₗ[k] End k T) (hc : ∀ u v, Commute (X u) (X v))
    (A : Submodule k (L →ₗ[k] L →ₗ[k] k)) (R : Submodule k L)
    (hR : ∀ v, v ∈ R ↔ ∀ η ∈ A, ∀ u, η v u = 0)
    (p m : ℕ) (hp : ¬ p ∣ m+1) (hmax : ∀ u, X u ^ (m+1) = 0)
    (hsum : ∀ v u, (∃ η ∈ A, η v u ≠ 0) → ∀ P Q : Submodule k T, IsCompl P Q →
      P ≤ P.comap (X v) → Q ≤ Q.comap (X v) → P ≤ P.comap (X u) → Q ≤ Q.comap (X u) →
      p ∣ finrank k P)
    (hex : ∃ u, X u ^ m ≠ 0) :
    (∀ (t : T) (φ : Dual k T), (∃ u, φ ((X u ^ m) t) ≠ 0) →
      LinearMap.ker ((ends t φ).comp X) ≤ R) ∧
    finrank k (L ⧸ R) + 1 ≤ finrank k T ∧
    ∀ F : Submodule k (End k T), F ≤ LinearMap.range X → F ≠ ⊥ → F.comap X ≤ R →
      (finrank k (L ⧸ R) : ℝ) + 2 * Real.sqrt (finrank k F) ≤ finrank k T := by sorry
end RankCriteria.StringTheorem

namespace RankCriteria.TopAction
open Module
variable {k T L : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L] [Infinite k]
/-- 22.3, algebraic part. For the given commuting action on a nonzero finite-dimensional space over an infinite field of characteristic p with j ≥ 1, support dimension at least jp and the stated mixed equations with invertible residue, p divides the dimension. Under the indicated power vanishing, both lower bounds hold, with the square-root term for any subspace of the image of the radical. -/
theorem bound (p : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial T]
    (X : L →ₗ[k] End k T) (hc : ∀ u v, Commute (X u) (X v))
    (A : Submodule k (L →ₗ[k] L →ₗ[k] k)) (R : Submodule k L)
    (hR : ∀ v, v ∈ R ↔ ∀ η ∈ A, ∀ u, η v u = 0)
    (hmix : ∀ v u, (∃ η ∈ A, η v u ≠ 0) →
      ∃ (K H z : End k T) (c : k), c ≠ 0 ∧ Commute (X v) z ∧ Commute (X u) z ∧
        IsNilpotent z ∧ X v*K - K*X v - (X u*H - H*X u) = c • (1 : End k T) + z)
    (j : ℕ) (hj : 0 < j) (hd : j*p ≤ finrank k (L ⧸ R)) :
    p ∣ finrank k T ∧
    ((∀ u, X u ^ (p-1) = 0) →
      (j+1)*p ≤ finrank k T ∧
      ∀ F : Submodule k (End k T), F ≤ R.map X →
        (finrank k (L ⧸ R) : ℝ) + 2 * Real.sqrt (finrank k F) ≤ finrank k T) := by sorry
end RankCriteria.TopAction

namespace RankCriteria.Flag
variable {k D W G : Type*} [Field k]
variable [AddCommGroup D] [Module k D]
variable [AddCommGroup W] [Module k W]
variable [AddCommGroup G] [Module k G]
variable (B : D →ₗ[k] W →ₗ[k] G)
variable [FiniteDimensional k D] [FiniteDimensional k G]
/-- 26.1, algebraic part. For a bilinear map with finite-dimensional first space and target, the successive kernel cuts and image enlargements form a finite flag with exact dimension balance and terminal containment. -/
theorem select :
    ∃ (ws : List W) (K : Submodule k D) (T : Submodule k G),
      Steps B ⊤ ⊥ ws K T ∧
      ws.length ≤ Module.finrank k D ∧
      Module.finrank k K + Module.finrank k T = Module.finrank k D ∧
      ∀ x : D, x ∈ K → ∀ w : W, B x w ∈ T := by sorry
end RankCriteria.Flag

namespace RankCriteria.FlagBlocks
open Module
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ}
variable {P j r L u b : ℕ}
variable {Z : Type*} [AddCommGroup Z] [Module k Z]
open TraceWord Survival SegmentCount
variable {I Y D Γ : Type*} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    [AddCommGroup D] [Module k D] {n : ℕ}
open Projection ExteriorRows FlagImages
/-- 26.2, algebraic part. Given the ordered flag, cocycle, transfer and lowering data, the count for a prefix containing all full slots holds with the triangular bound and with the square of the outside dimension. This gives the square-root estimate and the two endpoint inequalities for the stated prefix. Here P+1 is an odd prime, j ≥ 1 and r ≤ dim Y. The square-root conclusion uses c > 0 and u+j ≤ cP, and the endpoint conclusion uses u = min(a,s). -/
theorem terminal [Fact (P+1).Prime] [CharP k (P+1)]
    (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : (Fin r ⊕ I) → End k V) (G : (Fin r ⊕ I) → End k W)
    (hc : ∀ a b, Commute (g a) (g b))
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (U : Fin s → Set V) (hs : ∀ i x, x ∈ U i → ∀ a, g a x ∈ U i)
    (l : List (Fin r ⊕ I)) (w : Fin s → List (Fin r ⊕ I)) (v : Fin s → V) (hv : ∀ i, v i ∈ U i)
    (R : W →ₗ[k] Z)
    (hn : R (operator G l (M (fun i => operator g (w i) (v i)))) ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin s), (∀ i, (σ i).val / P = i.val / P) →
      R (operator G l (M (fun i => operator g (w (σ i)) (v (σ i))))) =
        (Equiv.Perm.sign σ : ℤ) • R (operator G l (M (fun i => operator g (w i) (v i)))))
    (hp : 2 ≤ P)
    (hl : l.length = (s+j)*P) (hout : cost (outside Sum.isLeft) l ≤ r*P)
    (hw : ∑ i, (w i).length = L)
    (htop : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), operator g a x ≠ 0 →
      a.length ≤ P+1)
    (hactive : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      operator g a x ≠ 0 → i.val < u)
    (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] Y)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k Y)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i))
    (E : Γ → List (Fin r ⊕ I) → Y →ₗ[k] k)
    (hσ : Monotone σ)
    (hbd : ∀ γ i xs, boundary (E γ) (fun x => f i (e x)) [] xs = 0)
    (ψ : (Γ → List (Fin r ⊕ I) → k) →ₗ[k] V)
    (hlower : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      2 ≤ cost (inside Sum.isLeft) a → operator g a x ≠ 0 →
      ∃ z : Fin r, Sum.inl z ∈ a ∧ ∃ y ∈ S n, operator g a x = ψ (remove E z y))
    (hj : 1 ≤ j) (hr : r ≤ finrank k Y) :
    j*P+L ≤ u ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (triangularBound σ) ∧
    j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (r^2) ∧
    (∀ c : ℕ, 0 < c → u+j ≤ c*P →
      (Real.sqrt (1+4*(c:ℝ)*((j:ℝ)*P+L-(L:ℝ)/P))-1)/(2*c) ≤ (finrank k Y:ℝ)) ∧
    (∀ a, u = min a s → j*P ≤ a ∧ j*P^3 ≤ (a+P-1)*(P-1)*(finrank k Y)^2 + P^2*finrank k Y) := by sorry
/-- 26.3, algebraic part. With the analogous degree-one data, the same transfer argument gives the improved block count and the corresponding endpoint estimates. Here P+1 is an odd prime, j ≥ 1 and r ≤ dim Y. The square-root conclusion uses c > 0 and u+j ≤ cP, and the endpoint conclusion uses u = min(a,s). -/
theorem terminal_one [Fact (P+1).Prime] [CharP k (P+1)]
    (M : MultilinearMap (RingHom.id k) (fun _ : Fin s => V) W)
    (g : (Fin r ⊕ I) → End k V) (G : (Fin r ⊕ I) → End k W)
    (hc : ∀ a b, Commute (g a) (g b))
    (he : ∀ a v, G a (M v) = M (fun i => g a (v i)))
    (U : Fin s → Set V) (hs : ∀ i x, x ∈ U i → ∀ a, g a x ∈ U i)
    (l : List (Fin r ⊕ I)) (w : Fin s → List (Fin r ⊕ I)) (v : Fin s → V) (hv : ∀ i, v i ∈ U i)
    (R : W →ₗ[k] Z)
    (hn : R (operator G l (M (fun i => operator g (w i) (v i)))) ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin s), (∀ i, (σ i).val / P = i.val / P) →
      R (operator G l (M (fun i => operator g (w (σ i)) (v (σ i))))) =
        (Equiv.Perm.sign σ : ℤ) • R (operator G l (M (fun i => operator g (w i) (v i)))))
    (hp : 2 ≤ P)
    (hl : l.length = (s+j)*P) (hout : cost (outside Sum.isLeft) l ≤ r*P)
    (hw : ∑ i, (w i).length = L)
    (htop : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), operator g a x ≠ 0 →
      a.length ≤ P+1)
    (hactive : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      operator g a x ≠ 0 → i.val < u)
    (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] Y)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k Y)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i))
    (E : List (Fin r ⊕ I) → Y →ₗ[k] k)
    (hσ : Monotone σ)
    (hbd : ∀ i xs, boundary E (fun x => f i (e x)) [] xs = 0)
    (ψ : ((I → k) × (Fin r → k)) →ₗ[k] V)
    (hlower : ∀ i, ∀ x ∈ U i, ∀ a : List (Fin r ⊕ I), a.length = P+1 →
      2 ≤ cost (inside Sum.isLeft) a → operator g a x ≠ 0 →
      ∃ z : Fin r, Sum.inl z ∈ a ∧ ∃ y ∈ S n, operator g a x = ψ (removeOne E z y))
    (hj : 1 ≤ j) (hr : r ≤ finrank k Y) :
    j*P+L ≤ u ∧ j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (min (triangularBound σ) (Nat.choose (r+1) 2 + (r-1))) ∧
    j*P^2+(P-1)*L ≤ r*P+(P-1)*capacity P u (r^2) ∧
    (∀ c : ℕ, 0 < c → u+j ≤ c*P →
      (Real.sqrt (1+4*(c:ℝ)*((j:ℝ)*P+L-(L:ℝ)/P))-1)/(2*c) ≤ (finrank k Y:ℝ)) ∧
    (∀ a, u = min a s → j*P ≤ a ∧ j*P^3 ≤ (a+P-1)*(P-1)*(finrank k Y)^2 + P^2*finrank k Y) := by sorry
end RankCriteria.FlagBlocks

namespace RankCriteria.FlagImages
open Module
open ExteriorRows Projection Lowering
variable {k G I D : Type*} [Field k] [AddCommGroup G] [Module k G]
    [AddCommGroup D] [Module k D] {r n : ℕ}
variable {Γ : Type*}
/-- 26.3, algebraic part. For an adapted flag with the alternating cocycle equation at every shift, the sum of the images obtained by removing a first exterior index satisfies the triangular bound. -/
theorem estimate (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] G)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k G)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i))
    (E : Γ → List (Fin r ⊕ I) → G →ₗ[k] k)
    (hσ : Monotone σ)
    (hc : ∀ γ i xs, boundary (E γ) (fun x => f i (e x)) [] xs = 0) :
    finrank k ↥(⨆ a, (S n).map (remove E a)) ≤ triangularBound σ := by sorry
/-- 26.3, algebraic part. For an adapted flag with the alternating cocycle equation, the degree-one output dimension satisfies the triangular bound and the improved bound with max(r−1,0) additional coordinates. -/
theorem estimate_one (σ : Fin r → Fin n)
    (e : (Fin r ⊕ I) → D) (f : Fin n → D →ₗ[k] G)
    (H : ℕ → Submodule k D) (S : ℕ → Submodule k G)
    (hH : ∀ i ≤ n, H i = Submodule.span k {z | ∃ x, i ≤ level σ x ∧ z = e x})
    (h0 : S 0 = ⊥)
    (hcut : ∀ i : Fin n, H (i.val+1) = H i.val ⊓ (S i.val).comap (f i))
    (hg : ∀ i : Fin n, S (i.val+1) = S i.val ⊔ (H i.val).map (f i))
    (E : List (Fin r ⊕ I) → G →ₗ[k] k)
    (hσ : Monotone σ)
    (hc : ∀ i xs, boundary E (fun x => f i (e x)) [] xs = 0) :
    finrank k ↥(⨆ a, (S n).map (removeOne E a)) ≤
      min (triangularBound σ) (Nat.choose (r + 1) 2 + (r - 1)) := by sorry
end RankCriteria.FlagImages

namespace RankCriteria.BlockArithmetic
open Module
open SegmentCount
/-- 26.4, algebraic part. For natural numbers with P ≥ 1, r ≤ t and b ≤ t², the active-prefix block inequality implies the polynomial inequality in the two endpoint dimensions. -/
theorem endpoints (P s a b t j r : ℕ) (hp : 1 ≤ P) (hr : r ≤ t) (hb : b ≤ t^2)
    (h : j*P^2 ≤ r*P + (P-1)*capacity P (min a s) b) :
    j*P^3 ≤ (a+P-1)*(P-1)*t^2 + P^2*t := by sorry
end RankCriteria.BlockArithmetic

end
