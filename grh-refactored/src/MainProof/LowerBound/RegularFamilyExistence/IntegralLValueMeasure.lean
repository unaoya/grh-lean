module

public import KeyTheorems.GoodTwists.RegularFamily.Twisting.SplitLevelLValueMeasures
public import MainProof.Data.CriticalPairs
import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
import MainProof.Data.LevelsAndForms
import MainProof.Data.CriticalPairs
import MainProof.Data.Sizes.Field
import MainProof.Data.Sizes.LogBound
import MainProof.Data.Sizes.Ranks
import MainProof.Data.Sizes.Scales
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs

/-! # Integral L-value measures for standard critical pairs -/

@[expose] public section

open ClassField CyclotomicTower NumberFields PadicHodge

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

/-- The algebraic part of a standard critical pair gives an integral L-value measure. -/
theorem integralAlgebraicPart_isIntegralLValueMeasure
    {pair : D.CriticalPair} (h_rank : pair.HasLiftRank (Fin (2 * pair.z))) :
    pair.IsIntegralLValueMeasure
      (fun ϑ ↦ AdmissibleData.CriticalPair.integralAlgebraicPart h_rank ϑ) := by
  have h_generator : (D.piMBar : ℂ) ≠ 0 := by
    have h_field : (D.piMBar : P.K) ≠ 0 :=
      NumberField.RingOfIntegers.coe_ne_zero_iff.mpr D.piMBar_ne_zero
    exact fun h ↦ h_field (Subtype.coe_injective h)
  have h_card := h_rank.card_le_twice_of_pointUpper_le
    (D.nat_le_of_hasLogBound : D.t ≤ D.n D.m)
  exact pair.integralAlgebraicPartAtLevel_measure_spec_of_splitGenerator
    (ambientRank := D.r * D.t) h_rank D.levelPrime_isSplitPrimeProductNorm 0
    (D.two_mul_rank_sq_lt_firstLevelPrime h_card)
    (h_card.trans D.nat_le_of_hasLogBound) D.range_chosenPlace
    (fun χ ↦ (D.levelPlaces χ).apart) (D.piMBar : ℂ) h_generator
    (fun _ _ _ ↦ norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)

end AdmissibleData
