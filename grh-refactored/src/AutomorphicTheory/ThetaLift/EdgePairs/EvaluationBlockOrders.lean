module

public import AutomorphicTheory.ThetaLift.EdgePairs.EvaluationCoordinates
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Adapted pair points in block order

The lower row coordinates are ordered by their blocks and the definite
coordinates by their columns. The same order applies when the final grading
has a smaller zero-degree index than the final definite space.
-/

open AutomorphicForm DiscreteSeries NumberFields UnitaryGroups Weil
open scoped Matrix

@[expose] public section

noncomputable section

namespace ThetaLift.Seesaw

/-- The adapted point obtained from the block order and the column orders of the three spaces. -/
def DoubleLiftData.evaluationPointOfBlockOrders
    {E S q X₂ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype S] [DecidableEq S] [Fintype q] [DecidableEq q] [Fintype X₂] [DecidableEq X₂]
    {r t i n₀ n₁ n₂ s₀ s₁ s₂ : ℕ} {N : E}
    {ε₀ : BlockIndex S (Fin t) (2 * i) → ℤˣ}
    {ε₁ : BlockIndex S (Fin t) (2 * i + 1) → ℤˣ}
    {ε₂ : BlockIndex S (Fin t) (2 * i + 2) → ℤˣ}
    {V₀ : Space E (BlockIndex S (Fin t) (2 * i)) ε₀}
    {V₁ : Space E (BlockIndex S (Fin t) (2 * i + 1)) ε₁}
    {V₂ : Space E (BlockIndex S (Fin t) (2 * i + 2)) ε₂}
    {Y₀ : Grading V₀ N (ColumnBasisIndex n₀) s₀}
    {Y₁ : Grading V₁ N (ColumnBasisIndex n₁) s₁}
    {Y₂ : Grading V₂ N X₂ s₂}
    (R : DoubleLiftData (ι := BlockIndex S (Fin t) (2 * i)) (ι' := BlockIndex S (Fin t) (2 * i + 1))
      (ι'' := BlockIndex S (Fin t) (2 * i + 2)) (X := ColumnBasisIndex n₀) (X' := ColumnBasisIndex n₁)
      (X₀ := X₂) (ColumnBasisIndex n₂) q Y₀ Y₁ Y₂)
    (ν : S ≃ Fin r) (plane : q ↪ ℕ) :
    G E (homSigns ε₁ (-ε₀ ⊕ᵥ ε₂)) :=
  R.evaluationPoint (pairAmbientCoordinateNumber ν t i)
    (columnBasisCoordinateNumber n₀) (columnBasisCoordinateNumber n₁)
    (columnBasisCoordinateNumber n₂) plane

/-- The block-ordered pair point is adapted to the splitting. -/
lemma DoubleLiftData.evaluationPointOfBlockOrders_isAdapted
    {E S q X₂ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype S] [DecidableEq S] [Fintype q] [DecidableEq q] [Fintype X₂] [DecidableEq X₂]
    {r t i n₀ n₁ n₂ s₀ s₁ s₂ : ℕ} {N : E}
    {ε₀ : BlockIndex S (Fin t) (2 * i) → ℤˣ}
    {ε₁ : BlockIndex S (Fin t) (2 * i + 1) → ℤˣ}
    {ε₂ : BlockIndex S (Fin t) (2 * i + 2) → ℤˣ}
    {V₀ : Space E (BlockIndex S (Fin t) (2 * i)) ε₀}
    {V₁ : Space E (BlockIndex S (Fin t) (2 * i + 1)) ε₁}
    {V₂ : Space E (BlockIndex S (Fin t) (2 * i + 2)) ε₂}
    {Y₀ : Grading V₀ N (ColumnBasisIndex n₀) s₀}
    {Y₁ : Grading V₁ N (ColumnBasisIndex n₁) s₁}
    {Y₂ : Grading V₂ N X₂ s₂}
    (R : DoubleLiftData (ι := BlockIndex S (Fin t) (2 * i)) (ι' := BlockIndex S (Fin t) (2 * i + 1))
      (ι'' := BlockIndex S (Fin t) (2 * i + 2)) (X := ColumnBasisIndex n₀) (X' := ColumnBasisIndex n₁)
      (X₀ := X₂) (ColumnBasisIndex n₂) q Y₀ Y₁ Y₂)
    (ν : S ≃ Fin r) (plane : q ↪ ℕ) :
    @UnitaryGroups.Space.Splitting.IsAdapted E _ _ _ _ _ _ _ _ _ _ _ _
      (@instDecidableEqSum _ _ Subtype.instDecidableEq inferInstance) _ _
      R.splitting (R.evaluationPointOfBlockOrders ν plane) 1 := by
  rw [DoubleLiftData.evaluationPointOfBlockOrders.eq_def]
  exact DoubleLiftData.evaluationPoint_isAdapted (E := E) (X'' := ColumnBasisIndex n₂) (q := q)
    (V := V₀) (V' := V₁) (V'' := V₂) (Y := Y₀) (Y' := Y₁) (Y'' := Y₂)
    R (pairAmbientCoordinateNumber ν t i)
    (columnBasisCoordinateNumber n₀) (columnBasisCoordinateNumber n₁)
    (columnBasisCoordinateNumber n₂) plane

end ThetaLift.Seesaw

end
