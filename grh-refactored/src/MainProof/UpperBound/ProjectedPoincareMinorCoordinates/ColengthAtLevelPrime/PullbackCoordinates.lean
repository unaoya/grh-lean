module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeStandardBounds
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ProjectedPoincareLocalInputs
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeColength
public import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtLevelPrime.UpOperator
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtLevelPrime.LatticeComparison
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtLevelPrime.ExponentBound
import AutomorphicTheory.ThetaLift.Divisibility.SourceMinorCoordinates
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeCharacters
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.Ranks
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule

/-!
# Coordinates for the level-prime Up pullback

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil HeckeColength ProductFormula

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace AdmissibleData

open Finset Real

open AutomorphicForm.IsSplitLevel
open Matrix Equiv IsSplitLevel NumberField Gf

variable {P : Parameters} (D : AdmissibleData P)

/-- The last-diagonal coordinates lie in the ramified Up-integral lattice, with
colength norm bounded by the level-prime loss. -/
theorem exists_levelPrimeUpPullbackCoordinates (ι : PrimePadicIso) (hN : (ι.prime : ℕ) = D.N) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.upIntegralSourceLatticeAt ι hN ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.levelPrimeLoss * Module.finrank ℂ D.SourceForm)) := by
  rcases ι with ⟨⟨p, hp⟩, iso⟩
  dsimp only at hN
  subst p
  let ι : PrimePadicIso := ⟨⟨D.N, hp⟩, iso⟩
  let : PadicPlace D.N := ι.place
  have h_split := D.N_modEq_one_conductor
  let : AutomorphicForm.IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
    P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N h_split
  let places := P.conjugateInducedPlaces D.towerExp D.N
  let δ := D.diagPoint 0 places
  have h_level (k : D.levelX 0) :
      (D.diagPointN 0)⁻¹ * k.val * D.diagPointN 0 ∈ integralAbove (D.X 0) D.N := by
    obtain ⟨a, -, ha⟩ := D.atPlaces_conj_mem_mirabolic k
    exact IsSplitLevel.mem_integralAbove_of_inclGL_eq ha
  have hδ (τ : D.Φ) :
      Matrix.GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) δ.val =
        diagGL fun i : D.X 0 ↦ if i.isLeft then 1 else Units.mk0 (D.N : ℂ_[D.N]) NeZero.out := by
    simpa only [δ, places, P.star_inducedPlace_mem_conjugateInducedPlaces D.towerExp D.N τ, ite_true] using
      P.map_adeleExtension_weightEmbedding_levelDiagonalPoint D.towerExp D.N h_split (D.InitIndex 0) places τ
  have h_points : D.dualPointN 0 * δ = D.diagPointN 0 := by
    simp [δ, dualPointN, diagPointN, diagPoint, places, IsSplitLevel.dualLevelDiagonalPoint, mul_assoc]
  have h_base := AutomorphicForm.integralFormAt_one_le_dualLevelDiagonalPoint
    P D.towerExp D.N h_split D.piNPlaces D.SourceForm
  rw [D.sourceForm_eq_levelSpace_zero] at h_base
  obtain ⟨cs, h_coords, h_colength⟩ :=
    AutomorphicForm.exists_coordinateLattice_endPow_of_last_diagonal
      (E := D.E) (I := D.InitIndex 0) (W := D.RamifiedSourceForm)
      (κ := D.liftColumnCounts) (K := D.levelX 0) (limit := D.levelPrimeLoss * Module.finrank ℂ D.SourceForm)
      ι (D.diagPointN 0) (D.dualPointN 0) δ h_points
      D.RamifiedSourceForm.subtype (IsSplitLevel.upOperator (D.formRepAtN 0)) (D.ϱ + 1)
      (by
        dsimp only [ι]
        with_reducible exact h_level)
      (by
        dsimp only [ι] at hδ ⊢
        with_reducible exact hδ)
      (by
        rw [← D.sourceForm_eq_levelSpace_zero]
        intro v hv
        apply D.upOperator_mem_sourceForm
        exact hv)
      (by
        dsimp only [dualPointN]
        with_reducible exact h_base)
      (by
        rw [← D.sourceForm_eq_levelSpace_zero]
        intro v hv
        apply D.upOperator_mem_integralFormAt_dualPoint
        exact hv)
      D.upIntegralExponent_le_levelPrimeLoss_mul_finrank
  refine ⟨cs, ?_, h_colength⟩
  rw [h_coords]
  have h_pullback := D.levelPrimeCoordinatePullback_le hp iso
  dsimp only [ι] at h_pullback ⊢
  apply h_pullback

end AdmissibleData

end
