-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RankCriteria.Definitions
public import RankCriteria.NewtonBasis

@[expose] public section
noncomputable section

namespace RankCriteria.PolynomialSpace

open Module

open MultiBox
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p s : ℕ} [Fact p.Prime]

private def choiceBox (b : Box p s ι) (a : ∀ i, Fin (weight b i + 1)) :
    Box p s ι :=
  ⟨fun i => ⟨(a i).val,
      lt_of_le_of_lt (Nat.le_of_lt_succ (a i).isLt) (b.val i).isLt⟩, by
    apply le_trans _ b.property
    exact Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (a i).isLt⟩

private theorem basisFun_mem (b : Box p s ι) :
    basisFun b ∈
      Submodule.span (ZMod p) (Set.range fun d : Box p s ι => ordinary d) := by
  classical
  choose c hc using fun i : ι =>
    NewtonBasis.expand (p := p) (weight b i) (b.val i).isLt
  have he : basisFun b =
      ∑ a : (∀ i, Fin (weight b i + 1)),
        (∏ i, c i (a i)) • ordinary (choiceBox b a) := by
    funext x
    rw [Finset.sum_apply]
    unfold basisFun
    simp only [hc]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.prod_mul_distrib] <;> rfl
  rw [he]
  refine Submodule.sum_mem _ fun a _ => ?_
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨choiceBox b a, rfl⟩

private theorem span_bound {K V α : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype α] (v : α → V) :
    finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card α := by
  classical
  let T : (α → K) →ₗ[K] V :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by
        intro c d
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        change (∑ i, (a * c i) • v i) = a • ∑ i, c i • v i
        simp only [Finset.smul_sum, mul_smul] }
  have hT : Submodule.span K (Set.range v) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    change (∑ j, (if j = i then (1 : K) else 0) • v j) = v i
    simp [ite_smul]
  calc
    finrank K (Submodule.span K (Set.range v)) ≤
        finrank K (LinearMap.range T) := Submodule.finrank_mono hT
    _ ≤ finrank K (α → K) := LinearMap.finrank_range_le T
    _ = Fintype.card α := by simp

theorem span (p s : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hli : LinearIndependent (ZMod p) (fun b : Box p s ι => basisFun b)) :
    Submodule.span (ZMod p) (Set.range fun b : Box p s ι => basisFun b) =
    Submodule.span (ZMod p) (Set.range fun b : Box p s ι => ordinary b) := by
  classical
  have hle :
      Submodule.span (ZMod p) (Set.range fun b : Box p s ι => basisFun b) ≤
      Submodule.span (ZMod p) (Set.range fun b : Box p s ι => ordinary b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact basisFun_mem b
  apply Submodule.eq_of_le_of_finrank_le hle
  calc
    finrank (ZMod p)
        (Submodule.span (ZMod p) (Set.range fun b : Box p s ι => ordinary b)) ≤
        Fintype.card (Box p s ι) :=
      span_bound (K := ZMod p) (fun b : Box p s ι => ordinary b)
    _ = finrank (ZMod p)
        (Submodule.span (ZMod p) (Set.range fun b : Box p s ι => basisFun b)) :=
      (finrank_eq_card_basis (Basis.span hli)).symm

end RankCriteria.PolynomialSpace

end
