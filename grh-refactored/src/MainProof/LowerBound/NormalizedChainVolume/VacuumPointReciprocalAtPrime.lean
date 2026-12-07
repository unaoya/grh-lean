module

public import MainProof.LowerBound.NormalizedChainVolume.VacuumPointReciprocal
public import MainProof.Data.CriticalPairs
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.LocalPrimeSums
import KeyTheorems.ChainVolume.MainPairFiniteBounds
import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
import MainProof.LowerBound.NormalizedChainVolume.ComparisonLevelNorm
import MainProof.LowerBound.NormalizedChainVolume.ComparisonResidueCardinality
import MainProof.LowerBound.NormalizedChainVolume.TestCoefficientBounds
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.ThetaLifts
public import MainProof.LowerBound.NormalizedChainVolume.ClassSumExchanges
public import MainProof.LowerBound.NormalizedChainVolume.CriticalPairs
public import MainProof.LowerBound.NormalizedChainVolume.HeckeValueFactors
public import MainProof.LowerBound.NormalizedChainVolume.TestFormPairings
public import MainProof.LowerBound.NormalizedChainVolume.UntwistedPairNorm

/-! # A finite-place bound for the main-pair reciprocal at the vacuum point -/

@[expose] public section

open ClassField CyclotomicTower NumberFields PadicHodge ProductFormula ThetaLift
open _root_.Exchange (heckeMainIndices)

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

/-- The normalized reciprocal at the vacuum point has the standard bound at
the selected embedding, with separate costs for the pairing, ratio, and prime sum. -/
theorem norm_mainPairReciprocalAtVacuumPoint_at_prime_le
    {q₂ : D.CriticalPair} (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₂_ram : q₂.IsRamified)
    (y₀ : Fin 12 × Unit → 𝔸f D.E)
    (hy₀ : P.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (Weil.finVec y₀) ≠ 0)
    (ι : PrimePadicIso) (τ : ClassField.MFoldTwist D.E (D.M * D.N) D.m)
    (j : D.LiftIndex) (i : ↥(heckeMainIndices D.m D.k))
    (h_ratio : τ.HasInverseRatioBoundAt (allowed := {w | D.IsChosen w}) (pointUpper := D.t)
      (weightUpper := 4 * D.b) ι (D.regularRatioLogBound ι.prime))
    (h_projection : D.HasRegularProjectionAndPairingBoundsAt (τ.powTwist j).toTameChar j ι) :
    ‖ι.iso (mainPairReciprocalAtVacuumPoint hq₂ y₀ j i (τ.powTwist j))‖ ≤
      Real.exp (D.mainPairProjectionPairingLogBound ι.prime + 2 * D.regularRatioLogBound ι.prime +
        2 * (ThetaFunction.localPrimeSumTotal P.d ι.prime
          (fun e ↦ D.placeOfInt (-ι.prime ^ e)) D.weight * Real.log ι.prime)) := by
  let ϑ := τ.powTwist j
  let p := (exchangePair j none).lowerPoint i
  have hp := isMainPair_lowerPoint_exchangePair_none j i.2
  have hq := mainPairEmptyRow_hasEmptyRow hp
  let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
  let firstPrimePlace (w : D.ChosenPlace 0) : (k : Fin 2) × D.ChosenPlace k := ⟨0, w⟩
  have h_family := chosenPlaces_isCommonResidueCardSubfamily (D := D) 0
  have h_rank := hq.hasLiftRank.card_le_twice_of_pointUpper_le
    (D.nat_le_of_hasLogBound : D.t ≤ D.n D.m)
  have h_integral := ClassField.CriticalPair.norm_map_untwistedIntegralAlgebraicPartAtLevel_le_one
    (levelModulus := D.M * D.N) (ambientRank := D.r * D.t) hq.hasLiftRank
    chosen D.range_chosenPlace.symm.subset (D.levelPlaces TameChar.one).apart firstPrimePlace
    h_family.injective h_family.card_eq h_family.residueCard_eq
    (D.two_mul_rank_sq_lt_firstLevelPrime h_rank) (h_rank.trans D.nat_le_of_hasLogBound)
    D.piMBar D.M (NeZero.ne D.M) (levelNorm_mem_chosenPlaces (D := D)) ι.iso
  let X := p.lValueData hp.hasLiftRank ϑ.toTameChar
  let φ := D.regularMainPairLift ϑ.toTameChar j ⟨p, hp⟩
  exact ClassField.CriticalPair.norm_padic_testFormReciprocal_le_of_pairRatio
    q₂ D.finite_isChosen ϑ.toTameChar ι (Fintype.card (ClassField.RankOneIndex p.z))
    ((mainPairEmptyRow hp).integralAlgebraicPart hq.hasLiftRank .one)
    (mainPairTestCoefficient hp hq₂ y₀) φ (X.descentPair.IsTestForm ι.prime)
    (mainPairTestCoefficient_ne_zero hp hq₂ y₀ hy₀) h_integral
    (fun e ↦
      let _ : PadicPlace ι.prime := e
      exists_mainPairTestForm_at_prime hp hq₂ y₀ hy₀ ι.prime ϑ h_ratio.coprime)
    (fun {_ _} hΞ hΞ' ↦ h_projection.mainPair ⟨p, hp⟩ hΞ hΞ')
    (h_ratio.norm_inv_ratio_le j q₂ 1 hq₂_ram)

end AdmissibleData
