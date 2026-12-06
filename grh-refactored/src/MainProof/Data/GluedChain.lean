module

public import MainProof.Data.CompositeLift
public import New.NumberTheory.Sizes.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import New.Setting.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion

/-!
## Relation to the literature

Source: undetermined.

# The plain tensor and the glued tensor at the split level prime
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open scoped TensorProduct

namespace New.Data

open TensorProduct Seesaw Space TensorChain

variable {P : Parameters} (D : Data P)

local notation "placesDividingPiN" => placesDividingLevelGenerator D.piN
  (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

local notation "GluingClass" => Seesaw.GluingClasses D.InitIndex placesDividingPiN D.N (D.ϱ + 1)

variable {D}

/-! ## Standard data -/

variable (D) in
/-- Let `ϑ` be a tame character and `ϑ.normQ = q` the product of the norms of the places in its
finite set `ϑ.Q`. Let the tuple of translations `t` be admissible for `q`: each matrix `t j`, times
the conjugate of `D.piM`, is integral at the places prime to `q`. Then the projection on the vacuum
at the places dividing `D.piN` and their conjugates fixes the translate `D.translateDatum t j` of
the integral vacuum by `t j`. -/
lemma vacuumProjFinPart_translateDatum
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) {t : D.Translations}
    (ht : t ∈ Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E))) (j : ℕ) :
    vacuumProjFinPart (D.homX j) placesDividingPiN (D.translateDatum t j) =
      D.translateDatum t j := by
  refine ThetaLift.Seesaw.vacuumProjFinPart_translateIntVacuum_of_mem_weightedChainTranslations
    (s := D.towerExp) (I := D.X) (D.homX j) D.piMBar placesDividingPiN (q := ϑ.normQ) (by simpa only [piM] using ht) ?_
  intro w hw
  have h_split : IsSplitLevel placesDividingPiN D.N :=
    isSplitLevel_placesDividingLevelGenerator
      (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  have hN : ↑D.N ∈ w.asIdeal := (h_split.natCast_mem_iff w).2 hw
  exact ⟨w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.coprime_mul_left.cast hN,
    (FinPlace.not_mem_and_star_not_mem_of_q_eq (S := {u | D.IsChosen u})
      (P.q_eq_of_modEq_one (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) hN)
      (fun u hu ↦ by
        obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
        rw [D.q_eq_levelPrime hi]
        exact D.nat_lt_of_hasLogBound)).2⟩

/-- The plain sum of vacuum translates underlying a glued chain datum is jointly invariant. -/
lemma isJointlyInvariant_unglued
    {ϑ : ClassField.TameChar D.E (D.M * D.N)} {Ψ : D.Translations →₀ ℂ}
    (h_support : ∀ x ∈ Ψ.support,
      x ∈ Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E)))
    (h_glued : IsPairedTensorInvariant (D.liftKernel ϑ) (D.ϱ + 1)
      (Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
        (Seesaw.doubleLiftGluingAt D.InitIndex placesDividingPiN D.N)
        (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ)) :
    IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • .id) D.translateDatum := by
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  have h_split : IsSplitLevel placesDividingPiN D.N :=
    isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_piN : D.piN ≠ 0 := left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _))
  have h_integral (j : ℕ) : D.levelX j ≤ stdLevel D.E (D.X j) :=
    (isLevel_lastRowCongruenceLevel (n := D.InitIndex j) D.chosenLevel h_piN).le
  have h_π (w : FinPlace D.E) (hN : ↑D.N ∈ w.asIdeal) : ¬D.IsChosen (star w) :=
    (FinPlace.not_mem_and_star_not_mem_of_q_eq (S := {u | D.IsChosen u})
      (P.q_eq_of_modEq_one h_mod hN) (fun u hu ↦ by
        obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
        rw [D.q_eq_levelPrime hi]
        exact D.nat_lt_of_hasLogBound)).2
  have h_invariant :=
    IsJointlyInvariant.of_gluedScaledVacuumTensorSum
      (P := P) (s := D.towerExp) (D.liftKernel ϑ) h_split D.piMBar
      (fun x hx ↦ by simpa only [piM] using h_support x hx)
      (fun w hw ↦ by
        have hN : ↑D.N ∈ w.asIdeal := (h_split.natCast_mem_iff w).2 hw
        exact ⟨w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.coprime_mul_left.cast hN, h_π w hN⟩)
      (fun j ↦ liftKernel_ω ..) h_integral h_glued
  rw [D.m_eq_two_mul_varrho_add_two, ← Nat.mul_succ 2 D.ϱ]
  exact h_invariant

end New.Data
