module

public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import KeyTheorems.GoodTwists.RegularFamily.SelmerHypothesesData
public import MainProof.Data.ChosenLevel
public import MainProof.Data.ChosenResidueGroupOrders
public import MainProof.Data.Defs

/-!
# Logarithmic allowances for regular twists

Primewise bounds for the inverse L-value ratio, the projection denominator,
and the pairing of main-pair projection lines.
-/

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
