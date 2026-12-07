module

public import MainProof.LowerBound.NormalizedChainVolume.ComparisonGluingData
import KeyTheorems.ChainVolume.CarrierForms.FirstFactorDegreeBounds
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonData

/-! # Columns and character weights of the first-factor series -/

open AutomorphicForm ClassField CyclotomicTower NumberFields Weil

@[expose] public section

open Exchange ThetaLift.Rows

namespace AdmissibleData

open Finset Matrix NumberField UnitaryGroups

variable {P : Parameters} {D : AdmissibleData P}


/-- The positive columns at the untwisted descent pair are those of the target parameter
at the stage weight. -/
lemma firstFactorSeries_colsPlus_eq (j : D.LiftIndex) :
    (untwistedDescentPair j).colsPlus =
      (fun τ ↦ SchurModule.positiveColumnCounts
        (SchurModule.targetParameterAt D.k (D.weight τ) D.halfGap)
        ((D.t : ℤ) / 2 - SchurModule.liftWeightAt (D.weight τ) D.halfGap j)) := by
  funext τ
  exact D.descentPair_colsPlus ClassField.TameChar.one j τ

/-- The first-factor character has minus the determinant count as its weight. -/
lemma firstFactorChar_hasWeight_neg_detIndex (j : D.LiftIndex)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) :
    (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j).HasWeight
      (fun τ ↦ -(Fintype.card (Exchange.DetIndex
        (fun a : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ a)
        D.reducedHalfGap) : ℤ)) (D.liftTamePart ϑ j) := by
  have hν := (D.hasWeight_liftChar (ϑ := ϑ.toTameChar) (j := j)).mul_upsilonU1_pow
    (Exchange.firstFactorCharExp D.t D.k j)
  have h_weight (τ : D.Φ) :
      (Exchange.firstFactorCharExp D.t D.k j : ℤ) - D.liftWeight j τ =
        -(Fintype.card (Exchange.DetIndex
          (fun a : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ a)
          D.reducedHalfGap) : ℤ) :=
    Exchange.firstFactorCharExp_sub_liftWeightAt_eq_neg_card_detIndex
      (weight := D.weight τ) D.k_pos j.property.1 D.k_even D.k_add_t_add_one_le_halfGap
  simpa only [← sub_eq_add_neg, h_weight] using! hν

end AdmissibleData
