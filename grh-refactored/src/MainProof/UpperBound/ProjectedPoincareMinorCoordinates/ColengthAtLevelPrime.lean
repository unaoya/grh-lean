module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeStandardBounds
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ProjectedPoincareLocalInputs
public import MainProof.Data.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeColength
public import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
import AutomorphicTheory.ThetaLift.Divisibility.SourceMinorCoordinates
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds

/-!
# Source colength at the level prime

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
private lemma upOperator_mem_sourceForm [PadicPlace D.N] {φ : D.FormX 0} (hφ : φ ∈ D.SourceForm) :
    IsSplitLevel.upOperator (N := D.N) (D.formRepAtN 0) φ ∈ D.SourceForm := by
  have h_mirabolic :
      D.levelX 0 ⊓ Gf.supportedOn (D.X 0) ↑(P.conjugateInducedPlaces D.towerExp D.N) =
        IsSplitLevel.mirabolic.map (IsSplitLevel.conjugatedLevelEmbedding
          (P.conjugateInducedPlaces D.towerExp D.N) (D.diagPointN 0)) := by
    simpa only [D.conjEmbedGL_def] using D.levelX_inf_supportedOn_eq_map_mirabolic 0
  simpa only [D.formRepAtN_def, D.sourceForm_eq_levelSpace] using
    IsSplitLevel.upOperator_mem_levelSpace_of_conjugatedMirabolic
      (E := D.E) (I := D.InitIndex 0) (W := D.FormX 0) (N := D.N)
      (P.conjugateInducedPlaces D.towerExp D.N) (D.levelX 0) (D.diagPointN 0)
      (IsSplitLevel.embedGL_mem_supportedOn _) (D.atPlaces_conj_mem_mirabolic (j := 0))
      h_mirabolic (algFormRep D.liftColumnCounts (D.lastEntry 0)) (φ := φ) hφ

/-- The upward operator sends integral forms at the level point to integral forms at its dual. -/
private lemma upOperator_mem_integralFormAt_dualPoint [PadicPlace D.N] {φ : D.FormX 0}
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
    simpa only [D.formRepAtN_def, D.diagPointN_mul_embedGL_diagNInv] using
      IsSplitLevel.gaugeLe_upOperator_conjugatedLevelEmbedding
        (E := D.E) (I := D.InitIndex 0) (N := D.N) (places := P.conjugateInducedPlaces D.towerExp D.N)
        (κ := D.liftColumnCounts)
        (e := D.lastEntry 0) (φ := φ) (c := 1)
        (D.diagPointN 0) hφ_gauge zero_le_one h_coeff
  exact And.intro h_up_source h_up_gauge

/-- The numerical colength exponent of the level-prime Up pullback fits in
the uniform level loss times the source dimension. -/
private lemma upIntegralExponent_le_levelPrimeLoss_mul_finrank [PadicPlace D.N] :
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

/-- At the level prime the upward operator gives source coordinates with the level-prime loss. -/
theorem exists_ramifiedSourceCoordinates_at_levelPrime
    {P : Parameters} (D : AdmissibleData P) (ι : PrimePadicIso)
    (hN : (ι.prime : ℕ) = D.N) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.ramifiedLocalSourceModuleAt ι ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^
        (D.levelPrimeLoss * Module.finrank ℂ D.SourceForm)) := by
  classical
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
  let diag := D.diagPointN 0
  let dual := D.dualPointN 0
  have h_level (k : D.levelX 0) :
      diag⁻¹ * k.val * diag ∈ integralAbove (D.X 0) D.N := by
    obtain ⟨a, -, ha⟩ := D.atPlaces_conj_mem_mirabolic k
    exact IsSplitLevel.mem_integralAbove_of_inclGL_eq ha
  have hδ (τ : D.Φ) :
      Matrix.GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) δ.val =
        diagGL fun i : D.X 0 ↦ if i.isLeft then 1 else Units.mk0 (D.N : ℂ_[D.N]) NeZero.out := by
    simpa only [δ, places, P.star_inducedPlace_mem_conjugateInducedPlaces D.towerExp D.N τ, ite_true] using
      P.map_adeleExtension_weightEmbedding_levelDiagonalPoint D.towerExp D.N h_split (D.InitIndex 0) places τ
  have h_not := D.levelPrime_notMem_smallNonsplitPrimes
  have h_limit := D.upIntegralExponent_le_levelPrimeLoss_mul_finrank
  have h_points : dual * δ = diag := by
    simp [dual, δ, diag, dualPointN, diagPointN, diagPoint, places,
      IsSplitLevel.dualLevelDiagonalPoint, mul_assoc]
  obtain ⟨cs, h_coords, h_colength⟩ :=
    AutomorphicForm.exists_coordinateLattice_endPow_of_last_diagonal
      (E := D.E) (I := D.InitIndex 0) (W := D.RamifiedSourceForm)
      (κ := D.liftColumnCounts) (K := D.levelX 0) ι diag dual δ h_points
      D.RamifiedSourceForm.subtype (IsSplitLevel.upOperator (D.formRepAtN 0)) (D.ϱ + 1) h_level hδ
      (fun _ hv ↦ D.upOperator_mem_sourceForm hv)
      (AutomorphicForm.integralFormAt_one_le_dualLevelDiagonalPoint
        P D.towerExp D.N h_split D.piNPlaces D.SourceForm)
      (fun _ hv ↦ D.upOperator_mem_integralFormAt_dualPoint hv) h_limit
  refine ⟨cs, ?_, h_colength⟩
  dsimp only [ramifiedLocalSourceModuleAt]
  rw [h_coords, D.localSourceModule_eq_atLevel h_not]
  intro φ hφ
  simp only [Submodule.mem_comap, LinearMap.restrictScalars_apply] at hφ
  simp only [Submodule.mem_comap, UpIntegralForm, integralFormPreimageOfPow,
    LinearMap.restrictScalars_apply]
  exact hφ

end AdmissibleData

end
