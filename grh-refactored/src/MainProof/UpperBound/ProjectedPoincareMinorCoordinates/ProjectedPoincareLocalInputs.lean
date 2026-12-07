module

public import MainProof.Data.LiftColumnCounts
public import MainProof.Data.GeneratorPlaces
public import MainProof.Data.CompositeLift
public import MainProof.Data.TerminalBranching
public import MainProof.Data.LevelPrimeCharacters
import MainProof.Data.LevelPrimes
public import MainProof.Data.UpperBoundProjectedPoincare
public import MainProof.Data.ProjectedPoincareMaps
public import MainProof.Data.RamificationProjection
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion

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
  have h_m := D.m_eq_two_mul_varrho_add_two
  have h_rank (i : Fin (D.ϱ + 1)) :
      Fintype.card (D.InitIndex (2 * (i : ℕ) + 1) ⊕ Unit) ≤ D.n D.m :=
    (D.card_X (2 * (i : ℕ) + 1)).le.trans (D.n_mono (by omega))
  have h_places : Finset.card D.piNPlaces = D.f :=
    card_placesDividingLevelGenerator (P := P) (s := D.towerExp)
      h_mod D.piN_mul_star
  have h_exp : Finset.card D.piNPlaces * D.n D.m * (D.ϱ + 1) ≤ D.f * D.m * D.n D.m := by
    rw [h_places]
    calc
      _ = D.f * (D.ϱ + 1) * D.n D.m := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h_M (w : FinPlace D.E) (hw : ↑D.N ∈ w.asIdeal) : ↑D.M ∉ w.asIdeal := by
    simpa [← piM_mul_star, FinPlace.Divides, w.isPrime.mul_mem_iff_mem_or_mem] using
      D.not_isChosen_of_N_mem hw
  obtain ⟨h_expanded_coeff, h_inv, h_lift⟩ :=
    Seesaw.expandGluedChainDatum_spec_of_support_and_rank (D.liftKernel ϑ) h_split
      h_rank h_M ϑ.coprime.coprime_mul_left h_coeff h_glued
  refine ⟨⟨h_expanded_coeff.support_subset, h_expanded_coeff.integral, ?_⟩, ?_, fun φ ↦ ?_⟩
  · intro hp σ
    have h_bound : 0 ≤ bound :=
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (h_coeff.sum_norm_le hp σ)
    have h_power : (D.N : ℝ) ^ (Finset.card D.piNPlaces * D.n D.m * (D.ϱ + 1)) ≤
        (D.N : ℝ) ^ (D.f * D.m * D.n D.m) := by
      exact_mod_cast Nat.pow_le_pow_right (NeZero.one_le (n := D.N)) h_exp
    exact (h_expanded_coeff.sum_norm_le hp σ).trans (mul_le_mul_of_nonneg_left h_power h_bound)
  · rw [D.m_eq_two_mul_varrho_add_two, ← Nat.mul_succ 2 D.ϱ]
    exact h_inv
  rw [compositeLift, ThetaLift.restrictPairedTensorLift, h_lift]
  let forms (j : ℕ) := AlgForm (D.X j)
    D.liftColumnCounts
    (fun τ ↦ lastWeightEntryAt j (D.n (j - 1)) (D.liftWeight j τ))
  have h_stage {l : ℕ} (hl : l = D.m) (F : ∀ j : ℕ, forms j) :
      LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(forms j)) hl (F l) = F D.m := by
    subst l
    rfl
  exact congrArg D.restrictToY (h_stage _ fun j ↦
    ThetaLift.weightedChainSum (D.liftKernel ϑ)
      (expandChain Ψ)
      D.translateDatum j φ)

end ExpandedChain

end AdmissibleData

end
