module

public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm
public import New.ThetaLift.UpperRow.ChainDatumExpansion
public import New.UpperBound.Size.ChainSize
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Chains.CompositeLogErrors
public import New.UpperBound.ChainCoefficientBounds
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.NumberTheory.PrimeSums.PrimeSumRemainder
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum

/-!
# Archimedean bounds for restricted chains and composite lifts

The prime sums bound the archimedean size of the chain after restriction to `Y_m`.
Expanding the glued tensor as a chain datum yields the bound for the composite lift.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

section SizeBound

open Finset Matrix Real

namespace New.Data

open Parameters Stirling

/-- The four terms of the squared-norm exponent of the composite lift beyond its main term:
row slack, chain expansion, restriction, and the excess of the long-row size. -/
noncomputable def compositeLiftLogError {P : Parameters} (D : Data P) : ℝ :=
  D.rowSizeSlack + ThetaLift.chainCombinationLogError D.levelX D.m
      (ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
          D.seesawChainCoeffBound)
      D.jetMapConjugateExponent D.rowSizeSum +
    ThetaLift.restrictionLogError D.E D.N D.branchingLogNormSqBound (D.m * D.halfGap) +
    ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum

/-- The four errors of the squared-norm exponent together are at most `errorUnit`. -/
lemma compositeLiftLogError_le_errorUnit {P : Parameters} (D : Data P) :
    D.compositeLiftLogError ≤ D.errorUnit := by
  have h_branch : D.branchingLogNormSqBound ≤ D.x ^ 70 := by
    simp only [branchingLogNormSqBound, tallColumnBoxBound, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    exact D.le_of_hasLogBound
  have h_classes (j : Fin D.m) :
      (Fintype.card (StdClasses (D.levelX j)) : ℝ) ≤ exp (D.x ^ 30) := by
    rw [← Nat.card_eq_fintype_card]
    exact D.card_stdClasses_le_exp (principalLevel_le_levelX ..)
      (by grw [card_X, D.n_mono j.isLt.le])
  have h_jet (j : ℕ) (hj : j < D.m) :
      D.jetMapConjugateExponent j - D.rowSizeSum j / 2 ≤ D.x ^ 50 := by
    rw [sub_le_iff_le_add]
    have h_upper : D.HasLogUpper (j : ℕ) (D.logX / 2 + 2) := D.hasLogUpper_of_le hj.le
    simp only [jetMapConjugateExponent, vacuumConjugateExponent, add_div, ← add_assoc,
      add_le_add_iff_right]
    grw [D.diagramWeight_le_rowMainLength_add_halfGap_sq hj, D.rowMainLength_add_halfGap_sq_le]
    simp only [n, sum_const, card_univ, card_range, nsmul_eq_mul]
    push_cast
    exact D.le_of_hasLogBound
  have h_coeff : ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
      D.seesawChainCoeffBound ≤ D.x ^ 60 := by
    have h_size : D.seesawChainCoeffBound = (D.M : ℝ) ^ (3 * D.f * D.m * D.n D.m ^ 2) := by
      rw [seesawChainCoeffBound, residueMatrixCardBound, ← D.m_eq_two_mul_varrho_add_two]
      push_cast
      ring
    rw [ThetaLift.expandedTranslationLogBound, D.card_X, h_size]
    exact D.le_of_hasLogBound
  have h_chain :
      ThetaLift.chainCombinationLogError D.levelX D.m
        (ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
          D.seesawChainCoeffBound)
        D.jetMapConjugateExponent D.rowSizeSum ≤
        2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) := by
    rw [ThetaLift.chainCombinationLogError, ThetaLift.chainLogClassCount, Fintype.card_pi]
    exact ThetaLift.chainSquaredNormExcess_le_of_stage_bounds
      (fun j ↦ Fintype.card (StdClasses (D.levelX j))) _ _
      (fun _ ↦ Fintype.card_pos) h_classes h_coeff h_jet
  have h_stirling : ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum ≤
      32 * (D.f * D.a * D.logB) :=
    D.card_aPlaces_mul_excess_le
  have h_rest : D.x ^ 70 + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) +
      32 * (D.f * D.a * D.logB) ≤ D.errorUnit / 2 := by
    have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
    simp only [hx]
    exact D.le_of_hasLogBound
  have h_rows : D.rowSizeSlack ≤ D.errorUnit / 2 := by
    have h_length : ((2 * D.a : ℕ) + 1 : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
    have h_box : D.rowSizeBoxCost ≤ 25 * D.logB := by
      rw [rowSizeBoxCost]
      grw [h_length, D.log_M_div_bigOmega_mem_Icc.2, log_pow, log_exp]
      exact le_of_eq (by ring)
    unfold rowSizeSlack
    grw [h_box]
    exact D.le_of_hasLogBound
  unfold compositeLiftLogError ThetaLift.restrictionLogError
  linarith only [h_rows, h_chain, h_branch, h_stirling, h_rest]

end New.Data

end SizeBound
