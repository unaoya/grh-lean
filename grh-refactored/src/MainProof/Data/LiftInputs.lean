module

public import MainProof.Data.PrimeLosses
public import MainProof.Data.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.InducedLevelPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaLift.UpperRow.RamifiedLiftVanishing
public import AutomorphicTheory.ThetaLift.Chains.TranslationVanishing
public import AutomorphicTheory.ThetaLift.UpperRow.DiagonalCharacterNorm
public import AutomorphicTheory.ThetaLift.UpperRow.LiftsAtLevelPrime
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.DiagonalPoints
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.EmbeddedMatrices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelPrimePlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueTranslations
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Size
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters
public import MainProof.Data.LiftCharacters
public import MainProof.Data.LiftRanks
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule

/-!
## Relation to the literature

Source: undetermined.

# Direct-lift inputs for the split level-prime bound

The Schrödinger operator supplies the direct lift at the level prime. The
chain character and the norm bounds control its comparison with the Up operator.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaFunction

@[expose] public section

open Selmer

local instance {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N (D.N_modEq_one_conductor)

namespace AdmissibleData

open scoped TensorProduct

/-! ## Reduction of all lifts to direct lifts at N -/

section ChainAtLevel

open Finset Real IsSplitLevel SemilocalField

variable {P : Parameters} (D : AdmissibleData P) (ϑ : ClassField.TameChar D.E (D.M * D.N)) [PadicPlace D.N]

local notation "Σ_N" => P.conjugateInducedPlaces D.towerExp D.N

local notation "placesDividingPiN" => placesDividingLevelGenerator D.piN
  (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

/-! ## Standard data -/

/-- Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite
datum. -/
noncomputable abbrev schrodingerOpAtN (j : ℕ) :
    (Matrix (D.X (j + 1)) (D.X j) (LocProd Σ_N) → ℂ) →ₗ[ℂ]
      Module.End ℂ (D.homX j).finitePart :=
  (D.liftKernel ϑ j).translatedSchrodingerOpAt (N := D.N)
    (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex j) D.piNPlaces)
    (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (j + 1)) D.piNPlaces)

/-- At the auxiliary split level the standard chain character is trivial on the
determinants of integral invertible matrices. -/
lemma detCharAt_chainChar_inclGL_eq_one (j : ℕ)
    {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (g : GL n O) :
    detCharAt (P := Σ_N) (D.liftChar (ϑ.pow (j + 1)) (j + 1)).baseChange r (inclGL g) = 1 := by
  have h_even : Even (Fintype.card (D.X 0)) := by grind [card_X, n_apply]
  rw [← Weil.Exchange.spaceChar_rankTwist
    (ν := D.liftChar (ϑ.pow (j + 1)) (j + 1)) h_even.two_dvd]
  refine detCharAt_inclGL _ (fun w hw ↦ ?_) ..
  have hwN := natCast_level_mem _ hw
  obtain ⟨hw_off, hstar_off⟩ := D.not_isChosen_of_N_mem hwN
  exact ThetaLift.charUnramifiedAt_rankTwist_of_natCast_mem
    (ϑ.pow (j + 1))
    (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap
      (ϑ.pow (j + 1)) (j + 1)) _ (dvd_mul_left ..) hwN
    (D.chiMLocal_eq_one_of_not_isChosen hw_off) (D.chiMLocal_eq_one_of_not_isChosen hstar_off)

section WeightBound

open Matrix NumberField

/-- `‖ιₚ (D.gluedFactor ϑ i)‖ ≤ (D.N : ℝ) ^ D.gluedPairLiftWeightSum i` bounds the glued
scalar by the sum of the lift weights selected at the level prime. -/
lemma norm_gluedFactor_le_liftWeights (i : ℕ) :
    ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ (D.N : ℝ) ^ D.gluedPairLiftWeightSum i := by
  classical
  have h_place (τ : D.Φ) :
      placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlace τ) := by
    simp [inducedPlace, placeOfEmb_comp_star]
  have h_places (τ : D.Φ) : placeOfEmb (weightEmbedding ιₚ τ) ∈ Σ_N :=
    (h_place τ).symm ▸ P.star_inducedPlace_mem_conjugateInducedPlaces D.towerExp D.N τ
  have h_norm (i k : ℕ) (n : Type) [Fintype n] [DecidableEq n] (S : Finset (FinPlace D.E)) :=
    IsSplitLevel.norm_detCharAt_diagN_le_of_hasWeight (I := n)
      (D.hasWeight_liftChar (ϑ := ϑ.pow i) (j := i)) k S h_places
  grw [gluedFactor, Units.val_mul, map_mul, norm_mul, h_norm, h_norm,
    ← prod_mul_distrib]
  calc
    _ = ∏ τ : D.Φ, (D.N : ℝ) ^ (if star (inducedPlace τ) ∈ placesDividingPiN
        then D.liftWeight (2 * i + 1) τ else D.liftWeight (2 * i + 2) τ) := by
      refine prod_congr rfl fun τ _ ↦ ?_
      by_cases hτ : star (inducedPlace τ) ∈ placesDividingPiN <;>
        simp [h_place, Parameters.conjugateInducedPlaces, hτ]
    _ ≤ (D.N : ℝ) ^ D.gluedPairLiftWeightSum i := by
      unfold gluedPairLiftWeightSum
      rw [prod_pow_eq_pow_sum]

/-- At the split level prime, the scalar that commutes a lift with the Up
operator has p-adic norm at most one. -/
lemma norm_upCommutationFactor_le_one (j : ℕ) :
    ‖ιₚ (D.upCommutationFactor ϑ j)‖ ≤ 1 := by
  simpa [upCommutationFactor, div_le_one₀, field] using
    norm_detCharAt_diagN_anti (D.n_mono j.le_succ)

end WeightBound

end ChainAtLevel

end AdmissibleData

end
