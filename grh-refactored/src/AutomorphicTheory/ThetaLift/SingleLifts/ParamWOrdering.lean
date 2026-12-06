module

public import Representations.DiscreteSeries.YoungDiagram.General.GridParameters
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import Foundations.LinearAlgebra.General.LinearAlgebra.WeightsAndPolynomials

/-!
# Order of the row parameter

The decreasing position of each Harish–Chandra parameter is its basis number.
-/

open MatrixAlgebra

@[expose] public section



namespace DiscreteSeries

/-- If the target parameter decreases along the numbering, the number of entries larger than the
entry at `i` is the number assigned to `i`. The name `decreasingPosition_paramW` referred to the
standard Harish–Chandra parameter for the row space. -/
lemma decreasingPosition_paramWAt {I : Type} [Fintype I] {r : ℕ}
    (number : I ≃ Fin r) (targetParameter : ℕ → ℤ) (h_anti : StrictAnti targetParameter)
    (i : I) : decreasingPosition (paramWAt number targetParameter) i = (number i : ℕ) := by
  exact card_filter_of_equiv_fin_mem_Ico number
    (q := fun j ↦ paramWAt number targetParameter i < paramWAt number targetParameter j)
    0 (number i) (by simp [paramWAt, h_anti.lt_iff_gt]) (by simp)

end DiscreteSeries
