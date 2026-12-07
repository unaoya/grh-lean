module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeStandardBounds
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ProjectedPoincareLocalInputs
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeColength
public import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import MainProof.Data.Defs
public import MainProof.Data.LiftRanks
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.SourceFormSpace
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeLiftLoss

/-!
# The Up colength exponent at the level prime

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

/-- The degree in the variable `a`, summed over all pairs of a class and a basis vector of the
values of source forms. A basis vector is a family of tableaux (`WeylIndex`), one for each infinite
place `τ : D.Φ` of `E`; its degree in `a` is the number of entries equal to `a` (`tableauWeight`),
summed over `τ`. -/
noncomputable def sumDegreeOf (a : D.X 0) : ℕ :=
  sumBasisTableauWeight (StdClasses (D.levelX 0))
    D.liftColumnCounts a

/-- The number `D.sumDegreeOf u` counts the entries equal to `u` in a family of tableaux, a basis
vector of the Weyl module in which source forms take values, summed over all pairs of a double coset
for the level `D.levelX 0` and such a basis vector. There are `D_X = finrank ℂ D.SourceForm` pairs,
and the mean is at most `D.f * D.a / D.k`. -/
private lemma mul_sumDegreeOf_le (u : D.X 0) :
    D.k * D.sumDegreeOf u ≤ Module.finrank ℂ D.SourceForm * (D.f * D.a) := by
  let J : Type := StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.liftColumnCounts
  have h_rank : Module.finrank ℂ D.SourceForm = Fintype.card J := by
    simp [J, Space.finrank_levelSpace_formTranslation (stdSpace D.E (D.X 0))
      (D.liftColumnCounts, D.lastEntry 0) 1 D.classAut_levelX_zero_eq_bot, -Fintype.card_pi,
      -MonoidHom.coe_range]
  have h_card : Fintype.card (D.X 0) = D.k := (D.card_X 0).trans D.n_apply_zero
  simpa only [sumDegreeOf, sumBasisTableauWeight, h_card, h_rank, J, AdmissibleData.f, Core.numInfPlaces] using!
    SchurModule.card_mul_sum_tableauWeight_over_basis_le (C := StdClasses (D.levelX 0))
      D.liftColumnCounts D.a u
      (fun τ ↦ sum_height_mul_columnCountsAt_le D.k D.t D.gap D.a D.aPlaces
        (D.liftWeight 1) τ h_card)

variable [PadicPlace D.N] in
/-- Exponent obtained by iterating the upward operator through the tower. -/
def upIntegralExponent := D.sumDegreeOf (.inr ()) * (D.ϱ + 1 + 1)

private local instance {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N
    D.N_modEq_one_conductor

/-- The numerical colength exponent of the level-prime Up pullback fits in
the uniform level loss times the source dimension. -/
lemma upIntegralExponent_le_levelPrimeLoss_mul_finrank [PadicPlace D.N] :
    (D.upIntegralExponent : ℝ) ≤ D.levelPrimeLoss * Module.finrank ℂ D.SourceForm := by
  classical
  unfold upIntegralExponent
  have h_x : 0 ≤ D.x := (HasLogBound.pos D).le
  have h_b : 0 ≤ D.b := (HasLogBound.pos D).le
  have h_count : (Fintype.card D.Φ : ℝ) ≤ #D.bPlaces * D.logB ^ 2 := by
    have h_nonneg : 0 ≤ P.constantBound :=
      (by norm_num : (0 : ℝ) ≤ 64).trans (le_constantBound (P := P)).1
    exact P.card_infinitePlace_le_mul_sq_of_towerDeg D.towerExp (HasLogBound.pos D)
      (Nat.cast_nonneg _) D.towerDeg_le_card_bPlaces_mul (by linarith [D.constantBound_le])
  have h_pairs : (D.ϱ + 1 + 1 : ℝ) ≤ 2 * (D.ϱ + 1) := by
    linarith [(Nat.cast_nonneg D.ϱ : (0 : ℝ) ≤ D.ϱ)]
  have h_rank : 2 * D.x * D.logB ^ 2 ≤ (D.k : ℝ) := D.le_of_hasLogBound
  have h_size : D.x * D.logB ^ 2 * (D.ϱ + 1 + 1) ≤ (D.k : ℝ) * (D.ϱ + 1) := calc
    _ ≤ D.x * D.logB ^ 2 * (2 * (D.ϱ + 1)) := by
      gcongr
    _ = (2 * D.x * D.logB ^ 2) * (D.ϱ + 1) := by ring
    _ ≤ _ := by gcongr
  have h_scale : (Fintype.card D.Φ : ℝ) * D.a * ((D.ϱ + 1 : ℝ) + 1) ≤
      D.k * ((D.ϱ + 1 : ℝ) * (#D.bPlaces * D.b)) := calc
    _ ≤ (#D.bPlaces * D.logB ^ 2) * (D.x * D.b) * ((D.ϱ + 1 : ℝ) + 1) := by
      rw [D.cast_a]
      gcongr
    _ = (D.x * D.logB ^ 2 * (D.ϱ + 1 + 1 : ℝ)) * (#D.bPlaces * D.b) := by ring
    _ ≤ (D.k * (D.ϱ + 1 : ℝ)) * (#D.bPlaces * D.b) :=
      mul_le_mul_of_nonneg_right h_size (mul_nonneg (Nat.cast_nonneg _) h_b)
    _ = _ := by ring
  refine AutomorphicForm.upColengthExponent_le_of_pairWeights D.bPlaces
    (fun i τ ↦ if star (inducedPlace τ) ∈ D.piNPlaces then D.liftWeight (2 * i + 1) τ
      else D.liftWeight (2 * i + 2) τ)
    (D.ϱ + 1) D.k (D.sumDegreeOf (.inr ())) (Module.finrank ℂ D.SourceForm)
    D.b (Fintype.card D.Φ * D.a) D.levelPrimeLoss D.k_pos
    (fun i _ τ hτ ↦ by
      have h_weight : (D.weight τ : ℝ) = D.b := by simp [D.weight_eq, hτ, D.cast_natB]
      rw [← h_weight]
      exact Nat.cast_le.2 (by
        split <;> simp [AdmissibleData.liftWeight, SchurModule.liftWeightAt, SchurModule.shiftedWeightAt]))
    (by exact_mod_cast D.mul_sumDegreeOf_le (.inr ()))
    (by push_cast; exact h_scale) ?_
  calc
    _ = (D.gluedLiftExponent : ℝ) := by
      simp only [gluedLiftExponent, gluedPairLiftWeightSum, Nat.cast_sum, Nat.cast_ite]
    _ ≤ D.levelPrimeLossAt := by
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ ≤ D.levelPrimeLoss := by
      simpa only [levelPrimeLossAt, levelPrimeLoss, gluedLiftExponent, gluedPairLiftWeightSum,
        usesFirstGluedWeight] using!
        ThetaFunction.gluedAndDirectLiftLossAt_le D.m (D.ϱ + 1) D.n D.liftWeight D.usesFirstGluedWeight
          (decFirst := fun ι τ ↦ let : PadicPlace D.N := ι
            Finset.decidableMem (star (inducedPlace τ)) D.piNPlaces) (inferInstance : PadicPlace D.N)

end AdmissibleData

end
