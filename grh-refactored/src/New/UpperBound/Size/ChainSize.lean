module

public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.ThetaFunction.JetEstimates.Size
public import New.NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.NumberTheory.Sizes.JetSizeBound
public import New.YoungDiagram.Sizes.RowSize
public import New.ThetaLift.UpperRow.ColumnLiftData
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum

/-!
# Archimedean size of the chain on the upper column

The row lengths of each lift diagram bound the conjugate norms of its jet map.
Summing over the classes and translations bounds the squared norm at each point of `X_m`.
The exponent keeps the logarithm of the class count, the coefficient bound, and the
sum of the individual kernel exponents.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Finset Real Parameters Stirling

/-- The norm exponent for one translate, from the vacuum bound, the number of jet
variables, and the Schur growth exponent of the rows. -/
noncomputable def jetMapConjugateExponent {P : Parameters} (D : Data P) (j : ℕ) : ℝ :=
  P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j) +
    Fintype.card (P.Φ D.towerExp) * (D.n (j + 1) * D.n j) * log (2 * ((D.a : ℝ) + 1) + 2) +
    ((∑ τ : D.Φ, ∑ i ∈ range (D.n j),
      (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℝ) /
        (D.a + 1)) + D.rowSizeSum j) / 2

end New.Data

end
