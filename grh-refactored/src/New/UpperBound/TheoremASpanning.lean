module

public import New.AutomorphicForm.SourceForms.Integrality
public import New.AutomorphicForm.SourceForms.RamifiedShortSpanning
public import New.UpperBound.ProjectedPoincareNorm
public import AutomorphicTheory.ThetaLift.Chains.ProjectedLiftSpanning
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts

/-!
# Integral ramified forms with bounded projected lifts

The ramified source is spanned by integral forms whose projected lifts satisfy
the archimedean bound for every translate.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters UnitaryGroups.Space Stirling

variable {P : Parameters} (D : Data P) {scale : ℂˣ}
variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

include h_scale in
/-- Integral ramified forms whose projected lifts have squared norm at most
`exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) +
  B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and
complex conjugate span the ramified source when `exp B` covers the short-basis threshold. -/
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ exp B) :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder +
          2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + B + D.compositeLiftLogError +
          log D.projectedPoincareClassFactor)} = ⊤ := by
  classical
  obtain ⟨Ψ, hΨ, hSeesaw⟩ := h_scale (.one : D.TameChar)
  let J : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + D.compositeLiftLogError
  obtain ⟨hWeak, hExpanded⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
  let weak := expandedChainDatum Ψ
  let coeffLog := ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
    D.seesawChainCoeffBound
  have hPos : 0 < D.seesawChainCoeffBound * (D.N : ℝ) ^ (D.f * D.m * D.n D.m) := by
    have hM : 0 < D.M := NeZero.pos D.M
    have hR : 0 < D.residueMatrixCardBound := pow_pos hM _
    have hN : 0 < D.N := D.N_prime.pos
    unfold seesawChainCoeffBound
    positivity
  have hFree (j : ℕ) (hj : j < D.m) : ∀ g, classAut stdRatPoints (D.levelX j) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, D.n_mono hj.le])
  have hGrowth (σ : ℂ ≃+* ℂ) (t : D.Translations) (j : ℕ) :
      D.translateDatum t j ∈ (D.liftKernel TameChar.one j).conjGrowth σ
        (exp (D.jetMapConjugateExponent j)) := by
    intro g g' ξ
    refine (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
      (P.isVacuumCombination_finHeisenbergOp (D.homX j) (t j)) g g' D.a.succPNat
      (D.isLiftWeight_columnCount j) ξ).trans_eq ?_
    rw [norm_map_star_piMBar_sq, Parameters.jetSizeBound, schurGrowthExponent,
      Fintype.card_prod (P.Φ D.towerExp), Fintype.card_prod, card_X, card_X]
    simp [jetMapConjugateExponent, rowSizeSum, jetSize, add_assoc, sum_add_distrib]
  have hMain :
      D.chainSize - #D.aPlaces * D.a * log D.N =
        D.mainAmount - D.m * D.totalRemainder +
          2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) +
          ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum := by
    rw [D.mainAmount_sub_add_two_mul_sum_gain, chainSize, ThetaLift.stirlingLevelExcess]
    ring
  have hRowSize : (∑ j ∈ range D.m, D.rowSizeSum j) ≤ D.chainSize + D.rowSizeSlack := by
    let row (j : ℕ) (τ : D.Φ) (i : ℕ) :=
      diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i)
    let excess (j : ℕ) (τ : D.Φ) (i : ℕ) := row j τ i - D.rowMainLength τ i
    have hExcess (j : ℕ) (hj : j < D.m) (τ : D.Φ) (i : ℕ) : excess j τ i ≤ D.halfGap ^ 2 := by
      have h := D.diagramWeight_le_rowMainLength_add_halfGap_sq hj τ i
      dsimp only [excess, row]
      omega
    have hq : 1 ≤ (D.M / P.bigOmega D.towerExp : ℝ) := D.le_of_hasLogBound
    have hCosts := ThetaLift.sum_stage_jetRowSize_le_of_excess_bounds hq
      (m := D.m) (rankBound := D.n D.m) (lengthBound := 2 * D.a)
      (shortBound := D.natB + D.offWeight) (excessBound := D.halfGap ^ 2)
      D.k_pos D.n D.longRowMainLength D.weight row excess
      (fun j _ ↦ D.k_le_n j) (fun _ hj ↦ D.n_mono hj.le) D.weight_le_natB_add_offWeight
      (fun j _ τ i _ ↦ by
        have h : row j τ i ≤ D.rowMainLength τ i + excess j τ i := by
          dsimp only [excess]
          omega
        simpa only [rowMainLength, shortRowMainLength] using h)
      (fun j hj τ i _ ↦ by
        have h := (Nat.add_le_add_left (hExcess j hj τ i) (D.rowMainLength τ i)).trans
          (D.rowMainLength_add_halfGap_sq_le τ i)
        simpa only [rowMainLength, shortRowMainLength] using h)
      (fun j hj τ i _ ↦ hExcess j hj τ i)
    have hLong : ∑ τ : D.Φ, D.jetSize (D.longRowMainLength τ) = #D.aPlaces * D.jetSize D.a := by
      simp [longRowMainLength, columnCount, apply_ite D.jetSize, D.jetSize_zero]
    calc
      _ ≤ D.m * ((∑ τ : D.Φ, D.jetSize (D.longRowMainLength τ)) +
            D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ)) +
          D.m * D.f * (D.rowSizeBoxCost * (D.natB + D.offWeight + D.n D.m * D.halfGap ^ 2)) := by
        simpa only [rowSizeSum, row, ThetaLift.jetRowSize, jetSize, rowSizeBoxCost, Nat.cast_mul,
          Nat.cast_add, Nat.cast_pow] using hCosts
      _ = _ := by
        rw [hLong, chainSize, rowSizeSlack]
        ring
  have hUpper (φ : D.RamifiedSourceForm) (σ : ℂ ≃+* ℂ)
      (hShort : ∀ g, weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp B)
      (y : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val y) ≤ exp (B + J) := by
    let ψ := chainCombination (TameChar.one : D.TameChar) weak D.translateDatum D.m φ
    have hChain : ThetaLift.ChainConjugateNormBound σ
        (Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j))) D.m weak
        (fun j ↦ exp (D.jetMapConjugateExponent j)) (√(exp B)) (ψ.val (D.borderU y)) := by
      simpa [ThetaLift.ChainConjugateNormBound, ψ, chainCombination, Finsupp.sum] using
        ThetaLift.chainConjugateNormBound_of_jointInvariance (D.liftKernel TameChar.one)
          hWeak.isJointlyInvariant hFree (fun _ ↦ exp_nonneg _)
          (fun t _ j _ ↦ hGrowth σ t j) φ.val.prop
          (fun g ↦ sqrt_le_sqrt (hShort g)) (Pi.mulSingle D.m (D.borderU y))
    have hCoeff : (∑ x ∈ weak.support, ‖σ (weak x)‖) ≤ exp coeffLog := by
      simp only [coeffLog, ThetaLift.expandedTranslationLogBound, D.card_X, exp_log hPos]
      exact hWeak.sum_norm_le rfl σ
    have hJet :
        2 * (ThetaLift.chainLogClassCount D.levelX D.m + coeffLog +
          ∑ j ∈ range D.m, D.jetMapConjugateExponent j) =
          (∑ j ∈ range D.m, D.rowSizeSum j) +
            ThetaLift.chainCombinationLogError D.levelX D.m coeffLog
              D.jetMapConjugateExponent D.rowSizeSum := by
      rw [ThetaLift.chainCombinationLogError, sum_sub_distrib, ← sum_div]
      ring
    have hSquare :
        weylNormSq (σ ∘ ψ.val (D.borderU y)) ≤
          exp (B + 2 * (ThetaLift.chainLogClassCount D.levelX D.m + coeffLog +
            ∑ j ∈ range D.m, D.jetMapConjugateExponent j)) :=
      hChain.weylNormSq_le_exp Fintype.card_pos hCoeff
    rw [hJet, ← add_assoc] at hSquare
    rw [hExpanded φ]
    calc
      _ ≤ exp (D.branchingLogNormSqBound - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N) *
          weylNormSq (σ ∘ ψ.val (D.borderU y)) :=
        ThetaLift.weylNormSq_smul_mulVec_le_of_mul_star (σ : ℂ →+* ℂ) (D.piN : D.E) D.N
          (by exact_mod_cast D.piN_mul_star) D.branchExponent D.branching D.branchingLogNormSqBound
          D.isBranchingMap_branching.weylNormSq_le (ψ.val (D.borderU y))
      _ ≤ exp (D.branchingLogNormSqBound -
            (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N) *
          exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) +
            ThetaLift.chainCombinationLogError D.levelX D.m coeffLog
              D.jetMapConjugateExponent D.rowSizeSum) := by
        grw [sum_branchExponent, hSquare]
      _ ≤ _ := by
        rw [← exp_add]
        apply exp_le_exp.2
        unfold J compositeLiftLogError ThetaLift.restrictionLogError
        linarith only [hRowSize, hMain]
  let S := D.piNPlaces.attach
  have hBoxes : Fintype.card (D.X 0) * D.f + boxes D.columnCount (Fintype.card (D.X 0)) ≤
      D.k * D.f + D.f * D.a := by
    have h : boxes D.columnCount (Fintype.card (D.X 0)) ≤ D.f * D.a := by
      simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦ D.sum_height_mul_columnCount_le τ
    have hRank : Fintype.card (D.X 0) = D.k := by rw [card_X, Data.n_apply_zero]
    rw [← hRank]
    exact Nat.add_le_add_left h _
  have hRange : D.RamifiedSourceForm =
      (AutomorphicForm.centralDifferenceProduct (κ := D.columnCount) (e := D.lastEntry 0)
        (K := D.levelX 0) S D.scalingGenerator).range := by
    have hOp : D.ramifyingOp S = AutomorphicForm.centralDifferenceProduct S D.scalingGenerator := rfl
    rw [D.ramifiedSourceForm_eq_range, ← hOp]
    congr 2
  have h_card : #D.piNPlaces = D.f :=
    card_placesDividingLevelGenerator D.N_modEq_one D.piN_mul_star
  have hThreshold : 4 ^ #S * (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ exp B := by
    simpa only [S, card_attach, h_card, shortSpanningThreshold] using hB
  let _ : Fintype D.chosenGL := Fintype.ofFinite _
  let coeff (u : D.chosenGL) : ℂ := Nat.card D.chosenGL * D.e₀.coeff u
  let project (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :=
    (D.Θ 1 (D.goodProjTranslate s z)) g
  let translate (s u : D.chosenGL) (g : Gf D.E (D.Y D.m)) :=
    g * firstBlockLift TameChar.one (u * s)
  have hProject (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
      project s z g = ∑ u, coeff u • (D.lowerChain TameChar.one z).val (translate s u g) := by
    change lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val g = _
    rw [lowerChainAtLevel_goodProjTranslate_apply]
  have hSpan := ThetaLift.span_integral_with_bounded_projectedLifts_of_centralDifferences
    (κ₀ := D.columnCount) (e₀ := D.lastEntry 0) (K₀ := D.levelX 0)
    (B := B) (J := J) (lastLevel (D := D) TameChar.one) S D.scalingGenerator
    (fun w _ ↦ mem_of_le_of_mem inf_le_left (D.scalarFin_scalingGenerator_mem_maxCompactAt w (D.X 0)))
    D.classAut_levelX_zero_eq_bot P.conductor_mem_differentIdeal hBoxes
    hThreshold D.RamifiedSourceForm hRange
    ((D.poincareAt g₀ t₀).comp D.RamifiedSourceForm.subtype) (D.lowerChain TameChar.one)
    project coeff translate hProject scale (fun φ ↦ compositeLift TameChar.one Ψ φ)
    hSeesaw hUpper
  refine eq_top_mono (span_mono ?_) hSpan
  rintro φ ⟨hInt, hBound⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, hInt ι.1⟩
  have hP : D.poincareAt g₀ t₀ (D.scaledInclusion scale φ) =
      (scale⁻¹).val • D.poincareAt g₀ t₀ φ := by simp [scaledInclusion]
  have hClass : Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) *
      (∑ u : D.chosenGL, ‖σ (coeff u)‖) ^ 2 ≤ D.projectedPoincareClassFactor := by
    simp only [coeff, map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← mul_sum,
      projectedPoincareClassFactor]
    calc
      _ ≤ Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) *
          ((Nat.card D.chosenGL : ℝ) * Nat.card D.chosenGL) ^ 2 := by
        gcongr
        exact D.sum_norm_map_e₀_coeff_le_card σ univ
      _ = _ := by ring
  calc
    _ ≤ Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) *
        (∑ u : D.chosenGL, ‖σ (coeff u)‖) ^ 2 * exp (B + J) := by
      change classSum stdRatPoints (lastLevel (D := D) TameChar.one)
        (fun g ↦ weylNormSq (σ ∘ project s (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) g)) ≤ _
      rw [hP]
      exact hBound s σ
    _ ≤ D.projectedPoincareClassFactor * exp (B + J) :=
      mul_le_mul_of_nonneg_right hClass (exp_nonneg _)
    _ = exp (B + J + log D.projectedPoincareClassFactor) := by
      rw [exp_add (B + J), exp_log D.projectedPoincareClassFactor_pos, mul_comm]
    _ = _ := by
      dsimp [J]
      congr 1
      ring

end New.Data

end
