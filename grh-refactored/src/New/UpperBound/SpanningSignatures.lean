module

public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm
public import AutomorphicTheory.AutomorphicForm.General.ShortForms
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts

/-!
# Seesaw, norm, and spanning signatures

The two chains, their coefficient data and terminal restriction enter the seesaw equation
as separate maps. The other relations express the conjugate norm after composing kernels
and restricting, the sum of jet costs by rows, and spanning by short ramified forms.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.UpperBound

open Finset Matrix NumberField Real

/-- The `i`th row counts all columns of height greater than `i` and less than the rank. -/
def diagramRowLength (columns : ℕ → ℕ) (rank i : ℕ) : ℕ :=
  ∑ h ∈ Ioo i rank, columns h

/-- Raising the rank can add only columns with heights in the newly admitted interval. -/
theorem diagramRowLength_le_add_band (columns : ℕ → ℕ) {n n' i : ℕ} :
    diagramRowLength columns n' i ≤ diagramRowLength columns n i +
      ∑ h ∈ Ico n n', columns h := by
  unfold diagramRowLength
  rw [← sum_union]
  · apply sum_le_sum_of_subset
    intro j hj
    have hj := mem_Ioo.mp hj
    exact mem_union.mpr (if h : j < n then .inl (mem_Ioo.mpr ⟨hj.1, h⟩)
      else .inr (mem_Ico.mpr ⟨le_of_not_gt h, hj.2⟩))
  · rw [disjoint_left]
    intro j hj hband
    exact (not_lt_of_ge (mem_Ico.mp hband).1) (mem_Ioo.mp hj).2

/-- The sum of the jet costs of the retained rows over stages and places. -/
def rowJetSizeSum {Place : Type*} [Fintype Place] (periodRatio : ℝ)
    (columns : Place → ℕ → ℕ) (rank : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, ∑ τ : Place, ∑ i ∈ range (rank j),
    jetRowSize periodRatio (diagramRowLength (columns τ) (rank (j + 1)) i)

/-- The total jet cost is bounded by one long and `k` short rows per place and stage,
plus the stated cost of the extra boxes. -/
def RowJetSizeBound {Place : Type*} [Fintype Place] (periodRatio : ℝ)
    (columns : Place → ℕ → ℕ) (rank : ℕ → ℕ) (long short : Place → ℕ)
    (k m : ℕ) (extra : ℝ) : Prop :=
  rowJetSizeSum periodRatio columns rank m ≤
    m * ((∑ τ : Place, jetRowSize periodRatio (long τ)) +
      k * ∑ τ : Place, jetRowSize periodRatio (short τ)) + extra

/-- An integral short family spans the chosen ramified subspace of a level space. -/
def ShortFormsSpan {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} (W : Submodule ℂ (levelSpace (algFormRep κ e) K))
    (B : ℝ) : Prop :=
  Submodule.span ℂ {φ : W | IsIntegralAndWeylNormSqLe B φ.val.val} = ⊤

end New.UpperBound
