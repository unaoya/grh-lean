module

public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.ThetaFunction.JetEstimates.Size
public import New.NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.NumberTheory.Sizes.JetSizeBound
public import New.YoungDiagram.Sizes.RowSize
public import New.ThetaLift.UpperRow.ChainConjugateNorm
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum

/-!
# Archimedean size of the chain on the upper column

The row lengths of each lift diagram bound the conjugate norms of its jet map.
Summing over the classes and translations bounds the squared norm at each point of `X_m`.
The exponent keeps the logarithm of the class count, the coefficient bound, and the
sum of the individual kernel exponents.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Finset Real Parameters Stirling

/-- The norm exponent for one translate, from the vacuum bound, the number of jet
variables, and the Schur growth exponent of the rows. -/
noncomputable def jetMapConjugateExponent {P : Parameters} (D : Data P) (j : ℕ) : ℝ :=
  P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j) +
    Fintype.card (P.Φ D.towerExp) * (D.n (j + 1) * D.n j) * log (2 * ((D.a : ℝ) + 1) + 2) +
    ((∑ τ : D.Φ, ∑ i ∈ range (D.n j),
      (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℝ) /
        (D.a + 1)) + D.rowSizeSum j) / 2

/-- One Heisenberg translate of the normalized vacuum has the jet bound with coefficient
norm sum at most one. -/
lemma translateDatum_mem_conjGrowth {P : Parameters} (D : Data P) (σ : ℂ ≃+* ℂ)
    (t : D.Translations) (j : ℕ) :
    D.translateDatum t j ∈ (D.liftKernel TameChar.one j).conjGrowth σ
      (exp (D.jetMapConjugateExponent j)) := by
  intro g g' ξ
  refine (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    (P.isVacuumCombination_finHeisenbergOp (D.homX j) (t j)) g g' D.a.succPNat
    (D.isLiftWeight_columnCount j) ξ).trans_eq ?_
  -- The conjugate of the jet scale `piMBar` has squared norm `M`.
  rw [norm_map_star_piMBar_sq, Parameters.jetSizeBound, schurGrowthExponent,
    Fintype.card_prod (P.Φ D.towerExp), Fintype.card_prod, card_X, card_X]
  simp [jetMapConjugateExponent, rowSizeSum, jetSize, add_assoc, sum_add_distrib]

/-- The logarithm of the number of adelic class tuples in the expansion of the chain. -/
noncomputable def chainLogClassCount {P : Parameters} (D : Data P) : ℝ :=
  log (Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)))

/-- The squared-norm error exponent is `2 (L + C + ∑ j, (E_j - R_j / 2))`, where
`L = chainLogClassCount`, `E_j = jetMapConjugateExponent j`, and `R_j = rowSizeSum j`.
The coefficient norm sum is bounded by `exp C`. -/
noncomputable def chainCombinationLogError {P : Parameters} (D : Data P) (C : ℝ) : ℝ :=
  2 * (D.chainLogClassCount + C +
    ∑ j ∈ range D.m, (D.jetMapConjugateExponent j - D.rowSizeSum j / 2))

/-- At each finite adelic point, the chain has squared norm at most
`exp (B + ∑ j, rowSizeSum j + chainCombinationLogError C)` if the source squared norm is
bounded by `exp B` and the coefficient norm sum is bounded by `exp C`. -/
lemma weylNormSq_chainCombination_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    {B C : ℝ} (hΨ : D.IsWeakChainDatum .one Ψ (exp C)) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (g : Gf D.E (D.X D.m)) :
    weylNormSq (σ ∘
        (chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ).val g) ≤
      exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) + D.chainCombinationLogError C) := by
  let ψ := chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ
  have h_class : exp D.chainLogClassCount =
      Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)) :=
    exp_log (Nat.cast_pos.mpr Fintype.card_pos)
  have h_chain : √(weylNormSq (σ ∘ ψ.val g)) ≤
      exp D.chainLogClassCount * (exp C * ((∏ j ∈ range D.m, exp (D.jetMapConjugateExponent j)) *
        √(exp B))) := by
    refine (sqrt_weylNormSq_chainCombination_le hΨ.isJointlyInvariant
      (fun j ↦ exp_nonneg (D.jetMapConjugateExponent j))
      (fun t _ j _ ↦ D.translateDatum_mem_conjGrowth σ t j)
      (fun g ↦ sqrt_le_sqrt (hB g)) g).trans ?_
    rw [h_class]
    gcongr
    exact hΨ.sum_norm_le rfl σ
  calc
    _ = √(weylNormSq (σ ∘ ψ.val g)) ^ 2 := (sq_sqrt (weylNormSq_nonneg _)).symm
    _ ≤ (exp D.chainLogClassCount * (exp C *
        ((∏ j ∈ range D.m, exp (D.jetMapConjugateExponent j)) * √(exp B)))) ^ 2 :=
      pow_le_pow_left₀ (sqrt_nonneg _) h_chain _
    _ = _ := by
      simp only [← exp_sum, ← exp_half, ← exp_add, ← exp_nat_mul]
      congr 1
      rw [chainCombinationLogError, sum_sub_distrib, ← sum_div]
      ring

/-- The non-row part of one kernel's logarithmic growth is at most `x ^ 50`. -/
private lemma jetMapConjugateExponent_sub_rowSize_le {P : Parameters} (D : Data P)
    {j : ℕ} (hj : j < D.m) :
    D.jetMapConjugateExponent j - D.rowSizeSum j / 2 ≤ D.x ^ 50 := by
  rw [sub_le_iff_le_add]
  have h_upper : D.HasLogUpper (j : ℕ) (D.logX / 2 + 2) := D.hasLogUpper_of_le hj.le
  simp only [jetMapConjugateExponent, vacuumConjugateExponent, add_div, ← add_assoc,
    add_le_add_iff_right]
  grw [D.diagramWeight_le_rowMainLength_add_halfGap_sq hj, D.rowMainLength_add_halfGap_sq_le]
  simp only [n, sum_const, card_univ, card_range, nsmul_eq_mul]
  push_cast
  exact D.le_of_hasLogBound

/-- For the numerical comparison in the main inequality, the class, coefficient and kernel
terms fit in `2 * (m * x ^ 30 + x ^ 60 + m * x ^ 50)`. -/
lemma chainCombinationLogError_le {P : Parameters} (D : Data P) {C : ℝ} (hC : C ≤ D.x ^ 60) :
    D.chainCombinationLogError C ≤ 2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) := by
  have h_card_pos : (0 : ℝ) < Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h_classes (j : Fin D.m) :
      (Fintype.card (StdClasses (D.levelX j)) : ℝ) ≤ exp (D.x ^ 30) := by
    rw [← Nat.card_eq_fintype_card]
    exact D.card_stdClasses_le_exp (principalLevel_le_levelX ..)
      (by grw [card_X, D.n_mono j.isLt.le])
  have h_class : D.chainLogClassCount ≤ D.m * D.x ^ 30 := by
    apply (log_le_iff_le_exp h_card_pos).2
    rw [exp_nat_mul]
    grw [Fintype.card_pi, Nat.cast_prod, h_classes, prod_const, card_univ, Fintype.card_fin]
  have h_jet : ∑ j ∈ range D.m, (D.jetMapConjugateExponent j - D.rowSizeSum j / 2) ≤
      D.m * D.x ^ 50 := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum fun _ hj ↦ D.jetMapConjugateExponent_sub_rowSize_le (mem_range.1 hj))
  unfold chainCombinationLogError
  linarith

/-- The slack from the short rows and extra boxes satisfies
`D.rowSizeSlack ≤ D.errorUnit / 2`. Each box costs at most `25 * D.logB`. -/
lemma rowSizeSlack_le_errorUnit_div_two {P : Parameters} (D : Data P) :
    D.rowSizeSlack ≤ D.errorUnit / 2 := by
  have h_length : ((2 * D.a : ℕ) + 1 : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
  have h_box : D.rowSizeBoxCost ≤ 25 * D.logB := by
    rw [rowSizeBoxCost]
    grw [h_length, D.log_M_div_bigOmega_mem_Icc.2, log_pow, log_exp]
    exact le_of_eq (by ring)
  unfold rowSizeSlack
  grw [h_box]
  exact D.le_of_hasLogBound

end New.Data

end
