module

public import NumberTheory.ClassField.NumberTheory.Twists.RankOneIndex
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacterQuotientPairs
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Scales
public meta import Mathlib.Tactic.Eqns
public import AutomorphicTheory.ThetaLift.DescentPair.ThetaLift
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import MainProof.Data.LevelsAndForms
public import AutomorphicTheory.ThetaLift.DescentPair.CriticalCharacterPairLift
public import AutomorphicTheory.ThetaLift.DescentPair.PairLiftLocalFactors
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.VectorKernel
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.CompatibleDiagramBoxes
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaFunction.Weil.DualPair.GaloisLaw
public import AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import MainProof.Data.PrimeLosses
public import MainProof.Data.ThetaLifts
public import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import AutomorphicTheory.ThetaLift.DescentPair.MainPairInverseRatioLogError
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import KeyTheorems.GoodTwists.RegularFamily.SelmerHypothesesData
public import KeyTheorems.ChainVolume.MainPairFiniteBounds
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaLift.PairLifts.MonomialWeylCoefficients
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.AdmissibleData
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import KeyTheorems.Exchange.NumberTheory.Twists.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationKernel
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import KeyTheorems.ChainVolume.HeckeValues.TestFormPairings
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal
public import KeyTheorems.ChainVolume.HeckeValues.MainPairReciprocal
public import KeyTheorems.ChainVolume.ChainVolumeBounds

/-! # CriticalPairs -/

/-! ## 臨界の組 -/

section CriticalPairs

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AdmissibleData.CriticalPair
end AdmissibleData.CriticalPair

@[expose] public section

open Selmer

namespace AdmissibleData

open Set NumberField Finset Fintype AutChar

variable {P : Parameters}

/-- The critical pairs for the chosen places, point bound and weight bound of `D`. -/
abbrev CriticalPair (D : AdmissibleData P) :=
  ClassField.CriticalPair D.E {w | D.IsChosen w} D.t (4 * D.b)

namespace CriticalPair

variable {D : AdmissibleData P} (p : D.CriticalPair)

/-- The pair satisfies the weight and residue character conditions for lift `j` of `D`. -/
abbrev IsMainPair (j : ℕ) : Prop :=
  ClassField.CriticalPair.IsMainPair p j D.m D.r D.chiMLocal (D.liftWeight j)

end CriticalPair

variable {D : AdmissibleData P}

variable (D) in
/-- The pair of the character `ν = (υ ^ (-Δ) χ) ^ n` and the integer `t`. Here
`υ = WeilData.upsilonU1` is the splitting character on the norm-one ideles, `Δ = D.gap`, and
`χ = D.chiM` has weight `0` and tame part `D.chiMLocal`, so `ν` has weight `-n Δ` and tame part
`D.chiMLocal ^ n`. As `D.untwistedLiftChar j = D.chiZero * (υ ^ (-Δ) χ) ^ j`, one has
`ν = D.untwistedLiftChar (i + n) / D.untwistedLiftChar i` for every `i`. -/
noncomputable def quotientPair (n : D.LiftIndex) : D.CriticalPair :=
  ThetaLift.liftCharacterQuotientPair D.chiM D.chiMLocal D.chiM_hasWeight
    (fun _ hw ↦ FinPlace.residueCharOnDivisors_eq_one_of_not_divides hw)
    D.t D.gap n.val D.nat_le_of_hasLogBound
    ((D.nat_le_of_hasLogBound : D.t ≤ D.gap).trans (Nat.le_mul_of_pos_left _ n.2.1))
    (by
      grw [(Set.mem_Icc.1 n.2).2]
      exact D.le_of_hasLogBound)

end AdmissibleData
end

end CriticalPairs

/-! ## L 値の資料 -/

section CharacterLiftNorm

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open PoincareMap

noncomputable section

section AlgebraicPartDefs

open Fintype

namespace AdmissibleData.CriticalPair

/-- The product of the residue characters of a critical pair and a tame twist is
trivial outside the chosen places and the twist conductor. -/
lemma mul_tamePart_eq_one_off_levelPlaces {P : Parameters} {D : AdmissibleData P}
    (p : D.CriticalPair) (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    ∀ w ∉ (D.levelPlaces ϑ).places, p.tamePart w * ϑ.tamePart w = 1 :=
  ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ϑ (D.levelPlaces ϑ)
    D.range_chosenPlace.symm.subset

variable {P : Parameters} {D : AdmissibleData P} {p : D.CriticalPair}
  {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n)
  (ϑ : (ClassField.TameChar D.E (D.M * D.N)))

/-- The lift data `ThetaLift.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when
`n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths
`c τ - z` and the character `ν ϑ`. -/
abbrev lValueData : LValueData D.E n :=
  ClassField.CriticalPair.lValueData H ϑ (D.levelPlaces ϑ)
    (p.mul_tamePart_eq_one_off_levelPlaces ϑ)

/-- The algebraic part `L^alg(z, ν ϑ)` times the group order and squared lift denominator. -/
def integralAlgebraicPart : ℂ :=
  ClassField.CriticalPair.integralAlgebraicPartAtLevel H ϑ (D.levelPlaces ϑ)
    (p.mul_tamePart_eq_one_off_levelPlaces ϑ) (D.piMBar : ℂ) D.M D.f D.chosenGroupOrder

end AdmissibleData.CriticalPair

end AlgebraicPartDefs

end
end

end CharacterLiftNorm

/-! ## 主の組の持ち上げ -/

section TargetTwistedLattice

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries ProductFormula

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- `targetTwistedLattice D` is the twisted lattice of the target forms with lifts
`D.Θ ϑ` at the terminal free levels. A twist `ϑ` is allowed at `p` when
`Nat.Coprime p ϑ.normQ`. -/
def targetTwistedLattice : TwistedLattice D.TargetForm (MFoldTwist D.E (D.M * D.N) D.m) :=
  AutomorphicForm.LevelPlaces.twistedLatticeOfFreeLevels
    (fun ϑ : MFoldTwist D.E (D.M * D.N) D.m ↦ D.levelPlaces ϑ.toTameChar)
    (fun ϑ ↦ blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
      (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m))
    (fun ϑ ↦ blockParabolicResidueDetChar (D.levelPlaces ϑ.toTameChar).placeAt
      (blockNumber D.m) Fin.succ
      (fun x l ↦ chainTamePart ϑ.toTameChar l ((D.levelPlaces ϑ.toTameChar).placeAt x)))
    D.Θ (fun p ϑ ↦ p.Coprime ϑ.normQ)
    (fun ϑ g ↦ classAut_lastResidueLevel_eq_bot ϑ.toTameChar g)

end AdmissibleData

end
end

end TargetTwistedLattice

section RegularTwistBounds

open ClassField CyclotomicTower NumberFields ProductFormula ThetaLift GoodTwists

@[expose] public section

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The normalized lift vector for a main pair at the given stage and tame character. -/
noncomputable abbrev regularMainPairLift (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (j : D.LiftIndex) (a : {pair : D.CriticalPair // pair.IsMainPair j}) :
    (a.val.lValueData a.prop.hasLiftRank ϑ).descentPair.FormV :=
  ClassField.CriticalPair.normalizedPairLiftAtLevel (P := P) (s := D.towerExp)
    (p := a.val) (n := ClassField.RankOneIndex a.val.z) a.prop.hasLiftRank
    ϑ (D.levelPlaces ϑ) (a.val.mul_tamePart_eq_one_off_levelPlaces ϑ) (D.piMBar : ℂ)

/-- The first level prime exceeds `(2 * k) ^ 2` when `k ≤ 2 * D.n D.m`. -/
lemma two_mul_rank_sq_lt_firstLevelPrime {k : ℕ} (hk : k ≤ 2 * D.n D.m) :
    (2 * k) ^ 2 < D.levelPrime 0 := by
  exact Nat.two_mul_sq_lt_of_le (hk.trans (by omega : 2 * D.n D.m ≤ 4 * D.n D.m))
    D.nat_lt_of_hasLogBound

end AdmissibleData
end

end RegularTwistBounds

/-! ## 対数の許容量 -/

section RegularFamilyBudget

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The bound `projectionDenominatorLogBudget = f a log³ b / (m k)` for the sum over all primes of the
logarithmic denominator bounds. The numerator is `D.errorUnit`, with `f` the number of infinite
places of `E`, `b` the weight scale of the data and `a = x b` for `x` the length of the prime sum;
`m` is the number of lifts and `k = r + 1 - m`.
The former name `denominatorBudget` referred to the total allowance used for the logarithmic
denominator estimates. -/
noncomputable abbrev projectionDenominatorLogBudget : ℝ := D.errorUnit / (D.m * D.k)

end AdmissibleData
end

end RegularFamilyBudget

section MainPairInverseRatioLogError

open CyclotomicTower

@[expose] public section

noncomputable section

namespace AdmissibleData

variable {P : Parameters}

/-- The logarithmic errors for the untwisted norm, projection denominators, two auxiliary
ratios and the two conjugate test-form multipliers in the inverse ratio of one main pair. -/
def mainPairInverseRatioLogError (D : AdmissibleData P) : ℝ :=
  ThetaLift.mainPairInverseRatioLogError (D.x ^ 33 + 8 * D.f)
    D.projectionDenominatorLogBudget D.x₁ (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)

end AdmissibleData

end
end

end MainPairInverseRatioLogError

section RegularTwistLogBounds

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil GoodTwists

@[expose] public section

open GoodTwists.Selmer Selmer

open ThetaLift.Rows

open GoodTwists

open Selmer Submodule AdmissibleData GaloisRep Polynomial Multiset Finset Real

namespace Selmer
open GoodTwists.Selmer
open GoodTwists.Selmer Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

variable {P : Parameters}

variable (D : AdmissibleData P) (p : ℕ)

/-- The sum of the tame loss at the level and the crystalline loss at `p`, before
multiplying by the local-degree allowance. -/
noncomputable abbrev defectBound (p : ℕ) : NNReal :=
  tameCrystallineDefectBound p D.M
    (tameDefectValuationCoefficient D.r D.t D.halfGap) D.m D.k D.halfGap D.natB

/-- The number `loc_p = 4 f defect_p`: a bound, per unit of rank, for the local defect above `p`.
Here `f = D.f` is the number of infinite places of `E`, and `defect_p = defectBound D p` is an
explicit number that depends only on `D` and `p`. -/
noncomputable abbrev localDefectBound : NNReal :=
  GoodTwists.Selmer.localDefectPerRankBound D.f (defectBound D p)

/-- The local-defect, twisted Selmer length, ramification, Ribet, and stabiliser allowances
for a projection, per unit rank. The ramification allowance has coefficient `2 t`, one
for each occurrence counted by the rank difference in the Ribet estimate.
The former name `clearingBound` referred to clearing the projection denominators with an
endomorphism. -/
noncomputable abbrev _root_.AdmissibleData.projectionDenominatorValuationBound : NNReal :=
  let groupVal := padicValNat p D.chosenGroupOrder
  let oddBound := oddClassLengthBoundingInteger D.t (P.algebraMap_mem_cycloField (s := D.towerExp))
  projectionDenominatorValuationBudget D.t
    (twistedSelmerLengthBudget p D.f D.r D.chosenGroupOrder (twistRamificationAllowance p))
    (twistRamificationAllowance p) (localDefectBound D p)
    (ribetErrorAtGroupVal D.t D.f (padicValNat p oddBound) groupVal D.halfGap) groupVal

end Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The logarithmic allowance for an inverse ratio at the prime `p`. -/
noncomputable def regularRatioLogBound (p : ℕ) : ℝ :=
  GoodTwists.Selmer.inverseRatioLogAtPrime p D.levelPrime (twistRamificationAllowance p)

/-- The logarithmic allowance for clearing a projection at the prime `p`. -/
noncomputable def regularProjectionLogBound (p : ℕ) : ℝ := D.projectionDenominatorValuationBound p * log p

/-- The allowance for a main-pair projection pairing includes the valuation of the rank-one
class number.
The former name `regularDenominatorBound` referred to the bound for the rank-one line in the
family of twists. -/
noncomputable def mainPairProjectionPairingLogBound (p : ℕ) : ℝ :=
  GoodTwists.Selmer.projectionPairingLogAtPrime p
    (Nat.card (StdClasses (n := Unit) D.chosenLevel)) (D.projectionDenominatorValuationBound p)

end AdmissibleData
end

end RegularTwistLogBounds

section RegularTwistBounds

open ClassField CyclotomicTower NumberFields ProductFormula ThetaLift GoodTwists

@[expose] public section

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The projection denominator and main-pair pairing bounds for the standard
lifts at a given stage, tame character, and p-adic embedding. -/
abbrev HasRegularProjectionAndPairingBoundsAt
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : D.LiftIndex) (ι : PrimePadicIso) : Prop :=
  ThetaLift.Selmer.HasProjectionAndPairingBounds ι.iso
    (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range
    (fun a : {p : D.CriticalPair // p.IsMainPair j} ↦
      a.val.lValueData a.prop.hasLiftRank ϑ)
    (D.regularMainPairLift ϑ j)
    (D.regularProjectionLogBound ι.prime)
    (D.mainPairProjectionPairingLogBound ι.prime)

end AdmissibleData
end

end RegularTwistBounds

section LiftVolumeLogBounds

open CyclotomicTower Real

@[expose] public section

open GoodTwists

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

variable {P : Parameters}

/-- The archimedean logarithmic bound for the comparison operator is
`3 * (D.f * D.m * D.b * D.logB ^ 2)`. -/
noncomputable abbrev comparisonOperatorArchLogBound (D : AdmissibleData P) : ℝ :=
  ThetaLift.comparisonOperatorArchLogBound D.f D.m D.b D.logB

/-- The logarithmic errors from the comparison determinant and the Hecke-value ratios
for one lift, per dimension. -/
noncomputable def liftDeterminantRatioLogError (D : AdmissibleData P) : ℝ :=
  (D.comparisonOperatorArchLogBound + D.r * D.projectionDenominatorLogBudget) +
    (10 * D.m * D.x₁ + D.k * D.mainPairInverseRatioLogError)

/-- The summed logarithmic bound for the scalar in the chain determinant ratio, before raising it to the
target dimension. There are `m.choose 2` pairs and at most `t` factors per pair. -/
noncomputable def chainDeterminantRatioScalarLogBound (D : AdmissibleData P) : ℝ :=
  ThetaLift.chainRatioScalarLogBound D.m D.t D.x₁

/-- The logarithmic bound for the chain reciprocal at a good twist at `p`. -/
noncomputable abbrev chainReciprocalLocalLogBound (D : AdmissibleData P) (p : ℕ) : ℝ :=
  ThetaLift.chainReciprocalLocalLogBound D.targetDim D.m D.t (D.regularRatioLogBound p)
    (ThetaLift.liftReciprocalLocalLogBound D.targetDim D.r D.k D.m
      (D.regularProjectionLogBound p) (D.mainPairProjectionPairingLogBound p) (D.regularRatioLogBound p)
      (ThetaFunction.localPrimeSumTotal P.d p (fun e ↦ D.placeOfInt (-p ^ e)) D.weight * log p))

end AdmissibleData
end

end LiftVolumeLogBounds

section MainPairHeckeBounds

open CyclotomicTower

@[expose] public section

open GoodTwists

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

variable {P : Parameters}

/-- The base logarithmic bound for a main Hecke pair,
`x ^ 33 + 8 * f + 2 * (f * m / k * b + 3 * x ^ 34)`.
It adds the denominator and Euler allowance to twice the coefficient allowance. -/
noncomputable abbrev mainPairBaseHeckeLogBound (D : AdmissibleData P) : ℝ :=
  ThetaLift.mainPairBaseHeckeLogBound D.x D.b D.f D.m D.k

/-- The jet cost subtracted from the main Hecke log bound, `∑ τ, D.jetSize (D.weight τ)`. -/
noncomputable abbrev mainPairHeckeJetLog (D : AdmissibleData P) : ℝ :=
  ThetaLift.mainPairHeckeJetLog D.weight D.jetSize

/-- The logarithmic bound for the chain reciprocal at an archimedean embedding. -/
noncomputable abbrev chainReciprocalArchLogBound (D : AdmissibleData P) : ℝ :=
  ThetaLift.chainReciprocalArchLogBound D.m D.targetDim D.comparisonOperatorArchLogBound
    (D.k * (D.mainPairBaseHeckeLogBound - D.mainPairHeckeJetLog))

end AdmissibleData
end

end MainPairHeckeBounds
