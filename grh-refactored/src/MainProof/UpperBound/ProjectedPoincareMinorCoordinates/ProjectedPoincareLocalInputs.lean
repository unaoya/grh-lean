module

public import MainProof.Data.PrimeLosses
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.CompositeLift
public import MainProof.Data.TerminalBranching
public import MainProof.Data.LevelPrimeCharacters
import MainProof.Data.ChosenPlaces
public import MainProof.Data.UpperBoundProjectedPoincare
public import MainProof.Data.PrincipalForms
public import MainProof.Data.PoincareMap
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.SourceFormSpace
public import MainProof.Data.RamificationProjection
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import MainProof.Data.Defs
public import MainProof.Data.Forms
public import MainProof.Data.GoodProjection
public import MainProof.Data.GoodTypes
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.GridNodes
public import MainProof.Data.LiftRanks
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters

/-!
# Inputs for the local bounds on the projected Poincaré map

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

section DualPoint

local instance {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N (D.N_modEq_one_conductor)

variable {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N]

/-- The point `δ_j^∨`, which takes the standard lattice to the dual lattice `L_j^∨` at `Σ_N`. -/
abbrev dualPointN (j : ℕ) : Gf D.E (D.X j) :=
  IsSplitLevel.dualLevelDiagonalPoint (N := D.N) (P.conjugateInducedPlaces D.towerExp D.N) (D.InitIndex j) D.piNPlaces

/-- The inverse split-level diagonal takes the level point to its dual. -/
lemma diagPointN_mul_embedGL_diagNInv (j : ℕ) :
    D.diagPointN j * IsSplitLevel.embedGL
      (IsSplitLevel.diagNInv (P := P.conjugateInducedPlaces D.towerExp D.N) (n := D.InitIndex j)) =
      D.dualPointN j := by
  simp only [diagPointN, diagPoint, dualPointN, IsSplitLevel.dualLevelDiagonalPoint,
    IsSplitLevel.levelDiagonalPoint, map_inv]

end DualPoint

variable {P : Parameters} (D : AdmissibleData P)

variable (g₀ : GInf D.E (D.signsY 0))
  (t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ) (scale : ℂˣ)

/-- Evaluate the projected map at a ramified source form using the scaled inclusion. -/
lemma projectedPoincareAt_apply (s : D.chosenGL) (φ : D.RamifiedSourceForm) :
    D.projectedPoincareAt g₀ t₀ scale s φ =
      D.goodProjTranslate s (D.poincareAt g₀ t₀ ((scale⁻¹ : ℂˣ).val • (φ : D.SourceForm))) := rfl

section ExpandedChain

open ThetaLift
open scoped TensorProduct
open TensorProduct Seesaw Space

variable {P : Parameters} {D : AdmissibleData P}

local notation "expandChain" =>
  ThetaLift.Seesaw.expandGluedChainDatum D.InitIndex D.piNPlaces D.N (D.ϱ + 1)

/-- The rank at each middle stage of a glued pair is at most the last rank. -/
private lemma middleRank_le_terminalRank (i : Fin (D.ϱ + 1)) :
    Fintype.card (D.InitIndex (2 * (i : ℕ) + 1) ⊕ Unit) ≤ D.n D.m := by
  have h_m := D.m_eq_two_mul_varrho_add_two
  exact (D.card_X (2 * (i : ℕ) + 1)).le.trans (D.n_mono (by omega))

/-- The expansion multiplicity is bounded by the standard level power. -/
private lemma gluedExpansionPower_le :
    (D.N : ℝ) ^ (Finset.card D.piNPlaces * D.n D.m * (D.ϱ + 1)) ≤
      (D.N : ℝ) ^ (D.f * D.m * D.n D.m) := by
  have h_places : Finset.card D.piNPlaces = D.f :=
    card_placesDividingLevelGenerator (P := P) (s := D.towerExp)
      D.N_modEq_one_conductor D.piN_mul_star
  have h_m := D.m_eq_two_mul_varrho_add_two
  have h_exp : Finset.card D.piNPlaces * D.n D.m * (D.ϱ + 1) ≤ D.f * D.m * D.n D.m := by
    rw [h_places]
    calc
      _ = D.f * (D.ϱ + 1) * D.n D.m := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast Nat.pow_le_pow_right (NeZero.one_le (n := D.N)) h_exp

/-- The conductor norm is a unit at each place dividing the gluing level. -/
private lemma natCast_M_notMem_of_N_mem (w : FinPlace D.E) (hw : ↑D.N ∈ w.asIdeal) :
    ↑D.M ∉ w.asIdeal := by
  simpa [← piM_mul_star, FinPlace.Divides, w.isPrime.mul_mem_iff_mem_or_mem] using
    D.not_isChosen_of_N_mem hw

/-- Reindexing a family of forms along the terminal-stage equality evaluates it at the terminal stage. -/
private lemma cast_formStage {l : ℕ} (hl : l = D.m) (F : ∀ j : ℕ, D.FormX j) :
    LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(D.FormX j)) hl (F l) = F D.m := by
  subst l
  rfl

open scoped Classical in
/-- Expanding a glued chain datum gives admissible coefficients and joint
invariance for the single lifts, and preserves the composite lift on each source form. -/
lemma expandedChainDatum_spec
    {ϑ : ClassField.TameChar D.E (D.M * D.N)}
    {Ψ : D.Translations →₀ ℂ} {bound : ℝ}
    (h_coeff : IsAdmissibleCoeffs
      (Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)) ∩
        Seesaw.translationsSupportedOn D.X {w : FinPlace D.E | ↑(D.M * ϑ.normQ) ∈ w.asIdeal})
      ϑ.normQ 1 (ϑ.Q = ∅) bound Ψ)
    (h_glued : IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1)
      (Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
        (Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
        (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ)) :
    IsAdmissibleCoeffs
      (Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N) (star (D.piM : 𝔸f D.E)))
      ϑ.normQ 1 (ϑ.Q = ∅) (bound * (D.N : ℝ) ^ (D.f * D.m * D.n D.m)) (expandChain Ψ) ∧
    IsJointlyInvariant (D.liftKernel ϑ) D.m (expandChain Ψ).support
      (fun x : D.Translations ↦ expandChain Ψ x • .id) D.translateDatum ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ =
        ThetaLift.restrictWeightedChainSum (D.liftKernel ϑ) (expandChain Ψ) D.translateDatum D.m
          D.SourceForm D.restrictToY φ := by
  classical
  have h_mod := D.N_modEq_one_conductor
  have h_split : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  obtain ⟨h_expanded_coeff, h_inv, h_lift⟩ :=
    Seesaw.expandGluedChainDatum_spec_of_support_and_rank (D.liftKernel ϑ) h_split
      middleRank_le_terminalRank natCast_M_notMem_of_N_mem ϑ.coprime.coprime_mul_left h_coeff h_glued
  refine ⟨⟨h_expanded_coeff.support_subset, h_expanded_coeff.integral, ?_⟩, ?_, fun φ ↦ ?_⟩
  · intro hp σ
    have h_bound : 0 ≤ bound :=
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (h_coeff.sum_norm_le hp σ)
    exact (h_expanded_coeff.sum_norm_le hp σ).trans
      (mul_le_mul_of_nonneg_left gluedExpansionPower_le h_bound)
  · rw [D.m_eq_two_mul_varrho_add_two, ← Nat.mul_succ 2 D.ϱ]
    exact h_inv
  rw [compositeLift, ThetaLift.restrictPairedTensorLift, h_lift]
  exact congrArg D.restrictToY (cast_formStage _ fun j ↦
    ThetaLift.weightedChainSum (D.liftKernel ϑ)
      (expandChain Ψ)
      D.translateDatum j φ)

end ExpandedChain

end AdmissibleData

end
