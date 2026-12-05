module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm
public import New.ThetaLift.UpperRow.ChainDatumExpansion
public import New.UpperBound.Size.ChainSize
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Chains.CompositeLogErrors
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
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

open Finset Matrix NumberField Real

/-- Subtracting the baseline row cost leaves the vacuum, the jet variables and
the diagram weights in the one-stage norm exponent. -/
private lemma jetMapConjugateExponentAt_sub_half_rowSize {Φ : Type} [Fintype Φ]
    (vacuum : ℝ) (sourceRank targetRank a : ℕ)
    (ranks : Φ → ℕ) (columns : Φ → ℕ → ℕ) (jetSize : ℕ → ℝ) :
    ThetaLift.jetMapConjugateExponentAt vacuum sourceRank targetRank a ranks columns jetSize -
      rowSizeSumAt sourceRank targetRank columns jetSize / 2 =
        vacuum + Fintype.card Φ * (targetRank * sourceRank) * log (2 * ((a : ℝ) + 1) + 2) +
          (∑ τ : Φ, ∑ i ∈ range sourceRank, (diagramWeight ranks columns (τ, i) : ℝ) / (a + 1)) / 2 := by
  unfold ThetaLift.jetMapConjugateExponentAt
  ring

/-- The two powers of the residue matrix count combine to three times the chain length. -/
private lemma seesawChainCoeffBound_residueMatrixCardBound
    (M f n m varrho : ℕ) (hm : m = 2 * varrho + 2) :
    seesawChainCoeffBound (residueMatrixCardBound M f n) m varrho =
      (M : ℝ) ^ (3 * f * m * n ^ 2) := by
  rw [seesawChainCoeffBound, residueMatrixCardBound, ← hm]
  push_cast
  ring

/-- The class counts come from a principal congruence subgroup at each stage.
The bound keeps the contributions of the classes, the expansion coefficients
and the per-stage jet excess explicit. -/
lemma _root_.ThetaLift.chainCombinationLogError_le_of_principalLevels
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (K : ∀ j, Subgroup (Gf E (n j))) [h_levels : ∀ j, IsLevel (K j)]
    (m r : ℕ) (δ : 𝓞 E) {G d : ℕ} [NeZero G] [NeZero d]
    (h_conductor : (d : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (h_div : δ ∣ (G : 𝓞 E))
    (h_principal : ∀ j : Fin m, principalLevel (n j) δ ≤ K j)
    (h_rank : ∀ j : Fin m, Fintype.card (n j) ≤ r)
    (ranks : ℕ → ℕ) (columns : InfinitePlace E → ℕ → ℕ) (a : ℕ)
    (vacuum : ℕ → ℝ) (jetSize : ℕ → ℝ) (N : ℕ) (coefficientBound : ℝ)
    {classLog coefficientLog rowLog : ℝ}
    (h_classBudget :
      let f := Core.numInfPlaces E
      let c : ℕ := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
      (4 * f * r ^ 2 : ℕ) * log c + (2 * f * r ^ 2 : ℕ) * log G ≤ classLog)
    (h_coefficientBudget :
      ThetaLift.expandedTranslationLogBound (stdSpace E (n m)) N m coefficientBound ≤ coefficientLog)
    (h_rowGap : ∀ j < m,
      ThetaLift.jetMapConjugateExponentAt (vacuum j) (ranks j) (ranks (j + 1)) a
        (rankAt fun _ : InfinitePlace E ↦ n (j + 1)) columns jetSize -
        rowSizeSumAt (ranks j) (ranks (j + 1)) columns jetSize / 2 ≤ rowLog) :
    let jet (j : ℕ) := ThetaLift.jetMapConjugateExponentAt (vacuum j) (ranks j) (ranks (j + 1)) a
      (rankAt fun _ : InfinitePlace E ↦ n (j + 1)) columns jetSize
    let row (j : ℕ) := rowSizeSumAt (ranks j) (ranks (j + 1)) columns jetSize
    let C := ThetaLift.expandedTranslationLogBound (stdSpace E (n m)) N m coefficientBound
    ThetaLift.chainCombinationLogError K m C jet row ≤
      2 * (m * classLog + coefficientLog + m * rowLog) := by
  intro jet row C
  let f := Core.numInfPlaces E
  let c : ℕ := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
  have h_classes (j : Fin m) : (Fintype.card (StdClasses (K j)) : ℝ) ≤ exp classLog := by
    have h_level : principalLevel (n j) (G : 𝓞 E) ≤ K j :=
      (principalLevel_le_of_dvd h_div).trans (h_principal j)
    have h_count : Nat.card (StdClasses (K j)) ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) :=
      UnitaryGroups.Space.card_stdClasses_le_shortBasis_mul_pow h_conductor G r (h_rank j) h_level
    rw [← Nat.card_eq_fintype_card]
    calc
      _ ≤ (c : ℝ) ^ (4 * f * r ^ 2) * (G : ℝ) ^ (2 * f * r ^ 2) := by exact_mod_cast h_count
      _ = exp ((4 * f * r ^ 2 : ℕ) * log c + (2 * f * r ^ 2 : ℕ) * log G) := by
        rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
          exp_log (Nat.cast_pos.2 (NeZero.pos G))]
      _ ≤ exp classLog := exp_le_exp.mpr h_classBudget
  rw [ThetaLift.chainCombinationLogError, ThetaLift.chainLogClassCount, Fintype.card_pi]
  exact ThetaLift.chainSquaredNormExcess_le_of_stage_bounds
    (fun j ↦ Fintype.card (StdClasses (K j))) jet row
    (fun _ ↦ Fintype.card_pos) h_classes h_coefficientBudget h_rowGap

namespace New.Data

open Parameters Stirling

/-- The four terms of the squared-norm exponent of the composite lift beyond its main term:
row slack, chain expansion, restriction, and the excess of the long-row size. -/
noncomputable def compositeLiftLogError {P : Parameters} (D : Data P) : ℝ :=
  rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
      (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp)) +
    ThetaLift.chainCombinationLogError D.levelX D.m
      (ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
          (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ))
      (fun j ↦ ThetaLift.jetMapConjugateExponentAt
        (P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j))
        (D.n j) (D.n (j + 1)) D.a (rankAt fun _ : D.Φ ↦ D.X (j + 1))
        (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) D.jetSize) (fun j ↦ rowSizeSumAt (D.n j) (D.n (j + 1))
          (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) D.jetSize) +
    ThetaLift.restrictionLogError D.E D.N D.branchingLogNormSqBound (D.m * D.halfGap) +
    ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum

/-! ## Standard data -/

/-- The four errors of the squared-norm exponent together are at most `errorUnit`. -/
lemma compositeLiftLogError_le_errorUnit {P : Parameters} (D : Data P) :
    D.compositeLiftLogError ≤ D.errorUnit := by
  let jetExponent (j : ℕ) := ThetaLift.jetMapConjugateExponentAt
    (P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j))
    (D.n j) (D.n (j + 1)) D.a (rankAt fun _ : D.Φ ↦ D.X (j + 1))
    (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) D.jetSize
  have h_branch : D.branchingLogNormSqBound ≤ D.x ^ 70 := by
    simp only [branchingLogNormSqBound, tallColumnBoxBound, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    exact D.le_of_hasLogBound
  have hRank (j : ℕ) : Fintype.card (D.X j) = D.n j :=
    DiscreteSeries.card_columnBasisIndex (columnStageRank_pos D.k_pos D.t j)
  have h_jet (j : ℕ) (hj : j < D.m) :
      jetExponent j - rowSizeSumAt (D.n j) (D.n (j + 1))
          (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
          D.jetSize / 2 ≤ D.x ^ 50 := by
    have h_upper : D.HasLogUpper (j : ℕ) (D.logX / 2 + 2) := D.hasLogUpper_of_le hj.le
    simp only [jetExponent, jetMapConjugateExponentAt_sub_half_rowSize, vacuumConjugateExponent]
    have h_row (τ : D.Φ) (i : ℕ) :
        diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1))
          (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (τ, i) ≤
          rowMainLengthAt D.k (firstRowExcessAt D.aPlaces D.a τ) (D.weight τ) i + D.halfGap ^ 2 := by
      have h_rank : rankAt (fun _ : D.Φ ↦ D.X (j + 1)) = fun _ ↦ D.n (j + 1) :=
        funext fun _ ↦ hRank (j + 1)
      rw [h_rank]
      exact SchurModule.diagramWeight_le_rowMainLength_add_halfGap_sq D.k D.t D.m D.halfGap
        D.weight (firstRowExcessAt D.aPlaces D.a)
        (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
        D.k_add_t_add_one_le_halfGap
        (show D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 from D.nat_le_of_hasLogBound) hj τ i
    have h_main (τ : D.Φ) (i : ℕ) :=
      ThetaLift.rowMainLength_add_halfGap_sq_le D.k D.a D.halfGap (D.natB + D.offWeight)
        (firstRowExcessAt D.aPlaces D.a τ) (D.weight τ) i
        (by unfold firstRowExcessAt; split_ifs <;> omega) (D.weight_le_natB_add_offWeight τ)
        D.nat_le_of_hasLogBound
    grw [h_row, h_main]
    simp only [n_apply, sum_const, card_univ, card_range, nsmul_eq_mul]
    push_cast
    exact D.le_of_hasLogBound
  have h_coeff : ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
      (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ) ≤ D.x ^ 60 := by
    rw [ThetaLift.expandedTranslationLogBound, hRank,
      seesawChainCoeffBound_residueMatrixCardBound _ _ _ _ _ D.m_eq_two_mul_varrho_add_two]
    exact D.le_of_hasLogBound
  have h_chain :
      ThetaLift.chainCombinationLogError D.levelX D.m
        (ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
          (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ))
        jetExponent (fun j ↦ rowSizeSumAt (D.n j) (D.n (j + 1))
          (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) D.jetSize) ≤
        2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) := by
    have h_principal (j : Fin D.m) : principalLevel (D.X j) (D.piM * D.piN) ≤ D.levelX j :=
      principalLevel_le_lastRowCongruenceLevel
        (principalLevel_le_levelOf_of_dvd (w := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
          (fun ⟨_, _, hw, _⟩ ↦ hw) (by simp))
        (dvd_mul_left ..)
    have h_div : D.piM * D.piN ∣ (↑(D.M * D.N) : 𝓞 D.E) := by
      simp [← piM_mul_star, ← piN_mul_star, mul_dvd_mul]
    refine ThetaLift.chainCombinationLogError_le_of_principalLevels
      D.levelX D.m (2 * D.n D.m) (D.piM * D.piN)
      (G := D.M * D.N) (d := P.q₁ D.towerExp * P.d)
      P.conductor_mem_differentIdeal h_div h_principal
      (fun j ↦ by
        rw [hRank]
        exact (D.n_mono j.isLt.le).trans (by omega))
      D.n (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) D.a
      (fun j ↦ P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j)) D.jetSize
      D.N (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ)
      ?_ h_coeff h_jet
    let f : ℕ := Core.numInfPlaces D.E
    let r : ℕ := 2 * D.n D.m
    let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * r) ^ 2) ^ 3
    have h_basis : (4 * f * (r : ℝ) ^ 2) * log c ≤ D.x ^ 29 := by
      simpa only [r, c, f, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound
    have h_index : 2 * f * (r : ℝ) ^ 2 ≤ D.x ^ 29 := by
      simpa only [r, f, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound
    calc
      _ = 4 * f * (r : ℝ) ^ 2 * log c + 2 * f * (r : ℝ) ^ 2 * log ↑(D.M * D.N) := by
        simp only [f, r, c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ D.x ^ 29 + D.x ^ 29 * log ↑(D.M * D.N) :=
        add_le_add h_basis (mul_le_mul_of_nonneg_right h_index (log_natCast_nonneg _))
      _ = D.x ^ 29 * (1 + log ↑(D.M * D.N)) := by ring
      _ ≤ D.x ^ 30 := by simpa using D.le_of_hasLogBound
  have h_stirling : ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum ≤
      32 * (D.f * D.a * D.logB) := by
    simpa only [ThetaLift.stirlingLevelExcess, jetSize, mainPrimeSum, Data.rootDisc] using
      New.card_mul_jetSize_sub_logMean_sub_logLevel_le P D.towerExp D.a D.m D.N D.M
        D.weight D.aPlaces D.logB D.nat_le_of_hasLogBound (NeZero.pos D.M) D.log_N_mem.1
        D.le_of_hasLogBound D.le_of_hasLogBound D.le_of_hasLogBound
  have h_rest : D.x ^ 70 + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) +
      32 * (D.f * D.a * D.logB) ≤ D.errorUnit / 2 := by
    have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
    simp only [hx]
    exact D.le_of_hasLogBound
  have h_rows : rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
      (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp)) ≤ D.errorUnit / 2 := by
    have h_length : ((2 * D.a : ℕ) + 1 : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
    have h_box : rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp) ≤ 25 * D.logB := by
      have h_omega : |P.bigOmega D.towerExp| ≤ 1 := by
        simpa using (D.hasLogUpper_iff.1
          (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))
      have h_ratio := Real.log_M_div_bigOmega_mem_Icc
        (M := (D.M : ℝ)) (Ω := P.bigOmega D.towerExp) (L := D.logB)
        Parameters.bigOmega_pos h_omega D.M_mem_Icc.1 D.le_of_hasLogBound
      rw [rowSizeBoxCostAt]
      grw [h_length, h_ratio.2, log_pow, log_exp]
      exact le_of_eq (by ring)
    unfold rowSizeSlackAt
    grw [h_box]
    exact D.le_of_hasLogBound
  unfold compositeLiftLogError ThetaLift.restrictionLogError
  linarith only [h_rows, h_chain, h_branch, h_stirling, h_rest]

end New.Data

end SizeBound
