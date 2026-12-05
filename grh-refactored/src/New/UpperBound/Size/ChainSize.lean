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

namespace ThetaLift

open Finset Real

/-- The norm exponent for one translate, from the vacuum bound, the number of jet
variables, and the Schur growth exponent of the rows. -/
def jetMapConjugateExponentAt {Φ : Type} [Fintype Φ]
    (vacuum : ℝ) (sourceRank targetRank a : ℕ) (ranks : Φ → ℕ) (columns : Φ → ℕ → ℕ)
    (jetSize : ℕ → ℝ) : ℝ :=
  vacuum +
    Fintype.card Φ * (targetRank * sourceRank) * log (2 * ((a : ℝ) + 1) + 2) +
    ((∑ τ : Φ, ∑ i ∈ range sourceRank, (diagramWeight ranks columns (τ, i) : ℝ) / (a + 1)) +
      rowSizeSumAt sourceRank targetRank columns jetSize) / 2

end ThetaLift

end
