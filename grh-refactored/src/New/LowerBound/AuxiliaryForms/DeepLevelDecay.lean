module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.OrbitalUnfolding
public import AutomorphicTheory.AutomorphicForm.DiscreteSeries.CuspOscillation
public import Representations.DiscreteSeries.StationaryPeriod
public import New.YoungDiagram.Grids.SteepNumbering
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PrincipalLevelPeriods
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.QuotientPeriods
public import Representations.DiscreteSeries.SteepParameters
public import New.YoungDiagram.Indices.RowIndices
public import New.AutomorphicForm.Levels.ChosenLevel
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters
public import New.LowerBound.GridPaths.PathData
public import New.ThetaLift.LowerRow.RowChain -- shake: keep

/-!
# Decay and majorants for deep-level restriction

The local coefficient bounds control their product at the infinite places.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

section DeepLevelTest

open New MeasureTheory Matrix Finset Fintype Norms.L2Operator ComplexConjugate Space DiscreteSeries
  U

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The type kernel is the product of the formal degrees times the product of the conjugate
matrix coefficients with both translating points equal to the identity. -/
lemma New.Exchange.typeKernel_eq_formalDegreeProduct_mul {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (l : NumberField.InfinitePlace E → HCParam s) (g : GInf E s) :
    typeKernel l s g =
      (∏ w : NumberField.InfinitePlace E, ((l w).formalDegree : ℂ)) *
        AutomorphicForm.translatedTypeCoefficient l 1 1 g :=
  typeKernel_eq_formalDegreeProduct_mul_translatedTypeCoefficient l g

end DeepLevelTest
