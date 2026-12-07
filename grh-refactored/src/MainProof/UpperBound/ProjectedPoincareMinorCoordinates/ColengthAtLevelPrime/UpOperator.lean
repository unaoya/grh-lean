module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ProjectedPoincareLocalInputs
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeColength
public import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeCharacters
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceFormSpace
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule

/-!
# Preservation under Up at the level prime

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

local instance {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N
    D.N_modEq_one_conductor

variable [PadicPlace D.N] in
/-- The part of the level of `X_j` supported above `N` is the stabiliser of the last basis
vector modulo `N`, embedded in a basis of `L_j`. -/
private lemma levelX_inf_supportedOn_eq_map_mirabolic (j : ℕ) :
    D.levelX j ⊓ supportedOn (D.X j) (P.conjugateInducedPlaces D.towerExp D.N) =
      mirabolic.map (D.conjEmbedGL j) := by
  have h_mod := D.N_modEq_one_conductor
  exact lastRowCongruenceLevel_inf_supportedOn_eq_map_mirabolic
    (I := D.InitIndex j) (N := D.N) (places := P.conjugateInducedPlaces D.towerExp D.N)
    (chosen := D.piNPlaces) (a := D.piN) (J := D.chosenLevel)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    levelOf_le_stdLevel (D.inf_supportedOn_le_chosenLevel natCast_level_mem)
    (fun _ ↦ mem_placesDividingLevelGenerator)
    (fun w hw ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star
      (mem_placesDividingLevelGenerator.1 hw))

/-- The upward operator preserves the standard source-form space. -/
lemma upOperator_mem_sourceForm [PadicPlace D.N] {φ : D.FormX 0} (hφ : φ ∈ D.SourceForm) :
    IsSplitLevel.upOperator (N := D.N) (D.formRepAtN 0) φ ∈ D.SourceForm := by
  have h_mirabolic :
      D.levelX 0 ⊓ Gf.supportedOn (D.X 0) ↑(P.conjugateInducedPlaces D.towerExp D.N) =
        IsSplitLevel.mirabolic.map (IsSplitLevel.conjugatedLevelEmbedding
          (P.conjugateInducedPlaces D.towerExp D.N) (D.diagPointN 0)) := by
    simpa only [D.conjEmbedGL_def] using D.levelX_inf_supportedOn_eq_map_mirabolic 0
  have h_diagonal : D.diagPointN 0 ∈
      Gf.supportedOn (D.X 0) ↑(P.conjugateInducedPlaces D.towerExp D.N) := by
    simpa only [diagPointN, diagPoint, IsSplitLevel.levelDiagonalPoint] using
      IsSplitLevel.embedGL_mem_supportedOn _
  rw [D.sourceForm_eq_levelSpace] at hφ ⊢
  have h_atPlaces := D.atPlaces_conj_mem_mirabolic (j := 0)
  have h_up := IsSplitLevel.upOperator_mem_levelSpace_of_conjugatedMirabolic
    (E := D.E) (I := D.InitIndex 0) (W := D.FormX 0) (N := D.N)
    (P.conjugateInducedPlaces D.towerExp D.N) (D.levelX 0) (D.diagPointN 0)
    (by with_reducible exact h_diagonal) (by with_reducible exact h_atPlaces)
    (by with_reducible exact h_mirabolic)
    (algFormRep D.liftColumnCounts (D.lastEntry 0)) (φ := φ) (by with_reducible exact hφ)
  simp only [D.formRepAtN_def]
  with_reducible exact h_up

/-- The upward operator sends integral forms at the level point to integral forms at its dual. -/
lemma upOperator_mem_integralFormAt_dualPoint [PadicPlace D.N] {φ : D.FormX 0}
    (hφ : φ ∈ IntegralFormAt D.SourceForm (D.diagPointN 0)) :
    IsSplitLevel.upOperator (N := D.N) (D.formRepAtN 0) φ ∈ IntegralFormAt D.SourceForm (D.dualPointN 0) := by
  have h_coeff (y : P.conjugateInducedPlaces D.towerExp D.N → ZMod D.N) :
      ‖ιₚ (IsSplitLevel.psiN y)‖ ≤ 1 := by
    rw [IsSplitLevel.psiN, P.norm_map_selfDualAddChar]
  have hφ_source : φ ∈ D.SourceForm := hφ.1
  have hφ_gauge : GaugeLe (p := D.N) (D.diagPointN 0) 1 φ := hφ.2
  have h_up_source := D.upOperator_mem_sourceForm (φ := φ) hφ_source
  have h_up_gauge : GaugeLe (p := D.N) (D.dualPointN 0) 1
      (IsSplitLevel.upOperator (D.formRepAtN 0) φ) := by
    have h_transport := IsSplitLevel.gaugeLe_upOperator_conjugatedLevelEmbedding
      (E := D.E) (I := D.InitIndex 0) (N := D.N) (places := P.conjugateInducedPlaces D.towerExp D.N)
      (κ := D.liftColumnCounts) (e := D.lastEntry 0) (φ := φ) (c := 1)
      (D.diagPointN 0) hφ_gauge zero_le_one h_coeff
    rw [D.diagPointN_mul_embedGL_diagNInv] at h_transport
    simp only [D.formRepAtN_def]
    with_reducible exact h_transport
  exact And.intro h_up_source h_up_gauge

end AdmissibleData

end
