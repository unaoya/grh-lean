module

public import MainProof.LowerBound.NormalizedChainVolume.ClassSumExchanges

public import KeyTheorems.ChainVolume.HeckeValues.HeckeValueFactors
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeReciprocals
public import KeyTheorems.Exchange.NumberTheory.Twists.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import MainProof.Data.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ProductFormula.PrimePadicIso
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs

/-!
# Factorization of the twisted Hecke value product

The lift character gives an upper interval of main pairs. The other factors come from the
remaining lower interval for the lift and the two signed characters. Their lengths and the
sum of squares of the three endpoints determine the factorization.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows Rows

open ThetaLift.Rows

open Exchange

open ProductFormula

noncomputable section

namespace AdmissibleData

open Fintype Finset Rows CriticalPair Exchange AutChar

variable {P : Parameters} {D : AdmissibleData P}

/-! ## Standard data -/

/-- Let `1 ≤ j ≤ m`, and let `exchangePair j none = (ν_j, z_*)` be the pair made from the character
of the `j`-th lift, of tame part `D.chiMLocal ^ j`, at the point
`z_* = mainPairPoint = 7 (m / 2) + k / 2`, where `m = D.m` and `k = D.r + 1 - m`. For
`7 (m / 2) < z ≤ z_*` the pair `lowerPoint z = (ν_j, z)` is a main pair for `j`. -/
lemma isMainPair_lowerPoint_exchangePair_none (j : D.LiftIndex) {z : ℕ}
    (hz : z ∈ Ioc (7 * (D.m / 2)) (mainPairPoint D.m D.k)) :
      AdmissibleData.CriticalPair.IsMainPair (D := D)
        (ClassField.CriticalPair.lowerPoint (exchangePair j none) z) j := by
  refine ClassField.CriticalPair.lowerPoint_isMainPair_of_weightShift (exchangePair j none)
    (shift := j + (D.t - 11 * D.m - 1) / 2) j.2 ?_ ?_ (Finset.mem_Ioc.1 hz).2 rfl ?_ (fun _ ↦ rfl)
  · grind [mainPairPoint, ten_thousand_le_m]
  · grind [ten_thousand_le_m]
  · have hj := j.2.2
    have h_rank := D.r_add_one
    have h_k := D.k_pos
    unfold AdmissibleData.t
    omega

end AdmissibleData

end
