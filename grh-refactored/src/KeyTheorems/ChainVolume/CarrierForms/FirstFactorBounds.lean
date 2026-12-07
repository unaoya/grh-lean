module

import KeyTheorems.ChainVolume.CarrierForms.FirstFactorClassSumBounds
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorKernelBounds
public import KeyTheorems.ChainVolume.CarrierForms.CarrierSeriesConjugation
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinateIntegrality

/-!
# The common scale for the first-factor series

Express the conjugated series as a double class sum of products of three definite theta
kernels. Their respective scales and the determinant denominator give an integral and small
Weyl vector.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil ThetaLift

@[expose] public section

open ChainVolume

open Exchange

open Rows ThetaLift.Rows

open _root_.Exchange (CarrierIndex FirstFactorIndex AddedIndex)

open _root_.Exchange (firstFactorChar firstFactorCharExp)

noncomputable section

open ThetaLift.Rows Rows ComplexConjugate in
/-- The scale for three definite kernels, including the hook denominator and the sign phase. -/
noncomputable def Exchange.leftSideSeriesScaleAt
    {n : Type} [Fintype n] [DecidableEq n]
    (P : Parameters) (s m j d δ g : ℕ) (H : ℤ) : ℂ :=
  let c₀ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin m) (CarrierIndex m)
  let c₁ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin j) (FirstFactorIndex n m j)
  let c₂ := ThetaLift.Rows.modKernelScaleAt P s δ d (AddedIndex m j) (FirstFactorIndex n m j)
  g * g * c₂ * H * c₀ * conj c₁ *
    thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))

end
