module

public import AutomorphicTheory.ThetaLift.Chains.VolumeReciprocal
public import New.ThetaLift.SingleLifts.ChainGoodLifts
public import New.LowerBound.Chain.Moduli
public import New.ThetaLift.LowerRow.RowChainLift
public import New.NumberTheory.PrimeSums.PrimeSumRemainder

/-!
# Normalized reciprocal of the chain determinant
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {P : Parameters} {D : Data P}

/-- The summed logarithmic bound for the scalar in the chain determinant ratio, before raising it to the
target dimension. There are `m.choose 2` pairs and at most `t` factors per pair. -/
noncomputable def chainDeterminantRatioScalarLogBound (D : Data P) : ℝ :=
  (D.m.choose 2 : ℝ) * (D.t * D.x₁)

/-- The twist-modulus power times the product of the ratios over pairs of lifts. -/
noncomputable def chainNormQRatioFactor (D : Data P) (e : ℤ) (ϑ : D.MFoldTwist) : ℝ :=
  ThetaLift.chainNormQRatioFactor D.m D.t e ϑ.toAutChar
    {w : FinPlace D.E | D.IsChosen w} ϑ.Q D.untwistedLiftChar

lemma chainNormQRatioFactor_eq (D : Data P) (e : ℤ) (ϑ : D.MFoldTwist) :
    chainNormQRatioFactor D e ϑ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := rfl

lemma chainNormQRatioFactor_one (D : Data P) (e : ℤ) :
    chainNormQRatioFactor D e 1 = 1 := by
  simp [chainNormQRatioFactor_eq, D.prod_quotientRatio_one, TameChar.normQ,
    toAutChar_one_and_toTwist_one_and_Q_one]

end New.Data
