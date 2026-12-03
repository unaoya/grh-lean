module

public import Foundations.LinearAlgebra.General.MatrixMinors.ScaledGramDeterminant
public import AutomorphicTheory.ThetaLift.Chains.RallisDeterminant
public import AutomorphicTheory.ThetaLift.Chains.RallisPairing
public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ChainDeterminants.ChainGramForms
public import New.ThetaLift.LowerRow.RowChainLift
public import New.LowerBound.ChainDeterminants.RallisHeckeOperator

/-!
# Determinant and norm of the lift chain

The Rallis inner-product formula controls the determinant and the norm of the successive lifts.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

open Finset LinearMap Module Multiplicative

attribute [local instance low] Fintype.ofFinite

section

variable {P : Parameters} (D : Data P)

/-- The product, in the order `j = 1, …, m`, of the operators `rallisOnGood` on the target forms for
the twists `ϑ ^ j` and the indices `j`. The `j`-th one is the series of Rallis' formula for the
`j`-th lift at `ϑ ^ j`, which acts as a spherical Hecke operator. -/
def rallisProduct (ϑ : D.MFoldTwist) : End ℂ D.TargetForm :=
  ((List.range D.m).map fun i : ℕ ↦ D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).prod

/-- The Gram form of the chain. For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are numbers `c ϑ`, a real `C`
(possibly `0`) such that for all `ϑ`, with `k = chainModulusExponent m t lastLevelIndexExponent`
* `‖c ϑ‖ ^ 2 = C (Nm Q) ^ k (∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ 2` (`HasAbsUpToNormPower`),
* `⟪Θ x, Θ y⟫ = c ϑ * c_Q ^ m * ⟪x, R y⟫` for all target forms `x` and `y`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`.
The proof uses `lastLevelIndexFactors`. -/
theorem exists_inner_chain_eq :
    ∃ c : D.MFoldTwist → ℂ,
      D.HasAbsUpToNormPower c (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j)
        (ThetaLift.chainModulusExponent D.m D.t D.lastLevelIndexExponent) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.TargetForm), inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
        c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m * inner ℂ x (D.rallisProduct ϑ y) := by
  -- By Rallis' formula the Gram form of the first lift in place `i` of the triangle, times
  -- `triangleGLCard false ϑ 0`, is a constant `C i` times the Gram form of the series
  -- `rallisFactor ϑ i` divided by `matrixCard ϑ`. The triangle multiplies these Gram forms.
  let matrixCard (ϑ : D.MFoldTwist) : ℂ := D.triangleFirstLiftMatrixCount false ϑ
  let rallisFactor (ϑ : D.MFoldTwist) (i : ℕ) : End ℂ D.TargetForm :=
    D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)
  let C := D.triangleFirstLiftRallisFactor false
  have hC_sum (i : ℕ) (hi : i < D.m) (ϑ : D.MFoldTwist)
      (y : D.triangleBase false) (x : D.TriangleForm false 0 0) :
      HasSum (fun γ : D.TriangleCoset false ϑ ↦ C i * D.triangleRallisTerm false ϑ i x y γ)
        (triangleGLCard false ϑ 0 *
          inner ℂ (D.triangleFirstLift false ϑ i x) (D.triangleFirstLift false ϑ i y)) :=
    (D.triangleFirstLiftRallis_spec false i hi ϑ y).2 x
  have h_first (i : ℕ) (hi : i < D.m) (ϑ : D.MFoldTwist) (x : D.PrincipalForm (D.spaceY 0))
      (y : D.TargetForm) :
      triangleGLCard false ϑ 0 *
          inner ℂ (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i x.val))
            (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i y.val.val)) =
        C i * inner ℂ x (((matrixCard ϑ)⁻¹ • rallisFactor ϑ i) y).val := by
    have h_series := D.hasSum_inner_rallisOperator (ϑ.pow (i + 1)) (i + 1) (D.spaceY 0) x y.val
    have h_first_series := hC_sum i hi ϑ y.val x.val
    unfold triangleRallisTerm at h_first_series
    rw [← D.triangleFirstLift_apply false ϑ i x.val,
      ← D.triangleFirstLift_apply false ϑ i y.val.val,
      h_first_series.unique ((h_series.div_const (matrixCard ϑ)).mul_left (C i)),
      div_eq_inv_mul, ← inner_smul_right]
    rfl
  obtain ⟨d, h_triangle, h_moduli⟩ := D.exists_isTriangle false
  obtain ⟨κ, hκ, h_weighted⟩ := h_triangle.exists_inner_weightedChain_eq_rallisProduct (h_moduli rfl)
    D.TargetForm.subtype matrixCard rallisFactor
    (fun i ↦ ⟨‖C i‖ ^ 2, by simp⟩) h_first
  have h_squares : D.HasAbsUpToNormPower κ
      (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j)
      ((D.m.choose 2 : ℤ) * ((D.t : ℤ) ^ 2 + (D.t : ℤ) ^ 2)) := by
    simp only [Prod.fst_prod, Prod.snd_prod, Prod.fst_mul, Prod.snd_mul, toAdd_prod,
      toAdd_mul, toAdd_ofAdd, one_mul] at hκ
    rw [sum_sigma', sum_const, card_sigma_Ioc, nsmul_eq_mul] at hκ
    exact hκ
  -- The level index contributes its fixed part and the modulus norm power.
  let indexConstant := ThetaLift.chainGramIndexConstant (D.Y D.m) D.columnsY
    D.lastLevelIndexConstant (D.descentPair .one 1) D.m
  let indexFactor (ϑ : D.MFoldTwist) : ℂ :=
    ThetaLift.chainGramIndexFactor indexConstant (D.twistModulus ϑ 0) D.lastLevelIndexExponent
  have h_index_factor : D.HasAbsUpToNormPower indexFactor 1 (D.lastLevelIndexExponent * 2) :=
    .of_norm_sq_eq_mul_card_zpow 0 (‖indexConstant‖ ^ 2)
      (D.lastLevelIndexExponent * 2) fun ϑ ↦ by
        simp [indexFactor, ThetaLift.chainGramIndexFactor, mul_pow, zpow_mul]
  refine ⟨fun ϑ ↦ ThetaLift.chainGramCoefficient (κ ϑ) indexConstant
    (D.twistModulus ϑ 0) D.lastLevelIndexExponent, ?_, fun ϑ x y ↦ ?_⟩
  · have h_coefficient : κ * indexFactor = fun ϑ ↦
        ThetaLift.chainGramCoefficient (κ ϑ) indexConstant (D.twistModulus ϑ 0)
          D.lastLevelIndexExponent := by
      funext ϑ
      rfl
    rw [← h_coefficient]
    simpa only [ThetaLift.chainModulusExponent, mul_one] using h_squares.mul h_index_factor
  · -- On the target the inner product is the index times a dimension times the Petersson product.
    have h_chain : inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
        stdLevelIndex (lastLevel ϑ.toTameChar) * Fintype.card (WeylIndex (D.Y D.m) D.columnsY) *
          (κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
            triangleGLCard false ϑ D.m) / (matrixCard ϑ) ^ D.m * inner ℂ x (D.rallisProduct ϑ y)) := by
      calc
        _ = _ := D.inner_lowerChainAtLevel ϑ x.val y.val
        _ = _ := congrArg (_ * ·) (h_weighted ϑ x.val y)
    have h_index := D.lastLevelIndexFactors_spec ϑ
    simp only [Fintype.card_eq_nat_card] at h_index
    have h_factor : (D.descentPair ϑ 1).gramFactor / matrixCard ϑ =
        (D.descentPair .one 1).chosenFactor * (D.descentPair ϑ 1).twistFactor :=
      (D.descentPair ϑ 1).gramFactor_div_card
    have h_scale := ThetaLift.levelIndex_mul_weightedChainGramFactor D.m
      (mul_ne_zero (triangleGLCard_cast_ne_zero false ϑ 0)
        (pow_ne_zero _ (triangleGLCard_cast_ne_zero false ϑ 1)))
      (triangleGLCard_cast_ne_zero false ϑ D.m)
      h_index h_factor (κ := κ ϑ)
    calc
      _ = (stdLevelIndex (lastLevel ϑ.toTameChar) *
          (κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
            triangleGLCard false ϑ D.m) / (matrixCard ϑ) ^ D.m)) *
            Fintype.card (WeylIndex (D.Y D.m) D.columnsY) * inner ℂ x (D.rallisProduct ϑ y) := by
        rw [h_chain]
        ac_rfl
      _ = _ := by
        rw [h_scale]
        simp only [ThetaLift.chainGramCoefficient, ThetaLift.chainGramIndexFactor,
          ThetaLift.chainGramIndexConstant, indexConstant]
        ac_rfl

/-- The chain Gram determinant factors into the stage Gram determinants and
the prescribed power of the twist modulus and Hecke ratios. The positive
constant is given by the chain and stage determinants at the trivial twist. -/
lemma chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero
    (h_target : finrank ℂ D.TargetForm ≠ 0) :
    let C := ThetaLift.chainDeterminantFactor (Icc 1 D.m) (D.Θ 1)
      (fun j ↦ D.goodLift ((1 : D.MFoldTwist).pow j) j)
    0 < C ∧ ∀ ϑ : D.MFoldTwist,
      ((D.Θ ϑ).normDet : ℂ) ^ 2 =
        ((C * ((ϑ.normQ : ℝ) ^
            (ThetaLift.chainModulusExponent D.m D.t D.lastLevelIndexExponent / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ) : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2 := by
  intro C
  let e := ThetaLift.chainModulusExponent D.m D.t D.lastLevelIndexExponent
  obtain ⟨c, h_modulus, h_gram⟩ := D.exists_inner_chain_eq
  obtain ⟨y, hy⟩ := finrank_pos_iff_exists_ne_zero.mp h_target.pos
  have hc : c 1 ≠ 0 := by
    intro h
    have h_inner : inner ℂ (D.Θ 1 y) (D.Θ 1 y) = 0 := by
      rw [h_gram, h, zero_mul, zero_mul]
    have h_inj : Function.Injective (D.Θ 1) :=
      (D.lowerChainAtLevel_injective 1).comp D.TargetForm.injective_subtype
    exact hy ((map_eq_zero_iff (D.Θ 1) h_inj).1 (inner_self_eq_zero.1 h_inner))
  have h_abs (ϑ : D.MFoldTwist) :
      ‖c ϑ‖ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ) := by
    have h_div : ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := by
      simpa only [Finset.prod_apply] using
        ClassField.HasAbsUpToNormPower.norm_div_eq h_modulus (base := (1 : D.MFoldTwist))
          (by simp [toAutChar_one_and_toTwist_one_and_Q_one])
          (by simp [prod_quotientRatio_one])
          (fun t ↦ by
            simp only [Finset.prod_apply, prod_sigma']
            exact prod_nonneg fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).nonneg t)
          hc ϑ
    rw [← h_div, norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hc)]
  have h_chain (ϑ : D.MFoldTwist) : (D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ =
      (c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ := by
    exact LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ by
      rw [comp_apply, adjoint_inner_right, h_gram, LinearMap.smul_apply, inner_smul_right]
  -- Take determinants in the norms of the chain and of the single lifts. The determinants of the
  -- series and the factor `c_Q` cancel.
  let index (i : Fin D.m) : D.LiftIndex := ⟨i + 1, by simp⟩
  let A (i : Fin D.m) := D.singleLiftGramConstant (index i)
  have hA_prod : ∏ i, A i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ (D.adjoint_singleLift_comp_eq (index i)).1
  have h_norm : 0 < ‖c 1‖ := norm_pos_iff.2 hc
  let gramConstant : ℝ := ‖c 1‖ * ‖∏ i, A i‖⁻¹
  have h_gramConstant : 0 < gramConstant := by
    dsimp only [gramConstant]
    positivity
  have h_factorization (ϑ : D.MFoldTwist) :
      ((D.Θ ϑ).normDet : ℂ) ^ 2 =
        ((gramConstant * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
          ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ) : ℝ) : ℂ) ^
          D.targetDim * ∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2 := by
    let cQ : ℂ := (D.descentPair ϑ 1).twistFactor
    let S (i : ℕ) := D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)
    -- The powers of `ϑ` have the same modulus `Q`, hence the same `c_Q`.
    have h_liftDet (i : Fin D.m) :
        ((D.goodLift (ϑ.pow (i + 1)) (i + 1)).normDet : ℂ) ^ 2 = (A i * cQ) ^ D.targetDim * (S i).det := by
      let j := index i
      let t := ϑ.pow (i + 1)
      have h_norm := (D.adjoint_singleLift_comp_eq j).2 t
      have h_stage := D.det_rallisOnGood_eq (D.spaceY 0) (D.spaceW j) t j
      rw [D.targetDim_eq_finrank_goodForm_spaceW j]
      unfold S
      rw [h_stage]
      refine MatrixAlgebra.normDet_sq_eq_pow_mul_det_of_inner_eq_smul _ _ fun x y ↦ ?_
      calc
        inner ℂ (D.goodLift t j x) (D.goodLift t j y) =
            inner ℂ x.val (((D.singleLift t j).adjoint ∘ₗ D.singleLift t j) y.val) :=
          (adjoint_inner_right (D.singleLift t j) x.val (D.singleLift t j y.val)).symm
        _ = A i * cQ * inner ℂ x (D.rallisOnGood (D.spaceW j) t j y) := by
          rw [h_norm, LinearMap.smul_apply, inner_smul_right]
          rfl
    have h_prod : ∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2 = ∏ i : Fin D.m,
      ((D.goodLift (ϑ.pow (i + 1)) (i + 1)).normDet : ℂ) ^ 2 := by
      rw [← prod_range fun i ↦ ((D.goodLift (ϑ.pow (i + 1)) (i + 1)).normDet : ℂ) ^ 2, range_eq_Ico,
        prod_Ico_add' (fun j ↦ ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2) 0 D.m 1,
        zero_add, Ico_add_one_right_eq_Icc]
    have h_eq : ((D.Θ ϑ).normDet : ℂ) ^ 2 =
        (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2 := by
      rw [h_prod]
      exact ThetaLift.normDet_sq_eq_mul_prod_of_rallis (D.Θ ϑ) D.m S A
        (fun i ↦ ((D.goodLift (ϑ.pow (i + 1)) (i + 1)).normDet : ℂ) ^ 2)
        (c ϑ) cQ hA_prod (h_chain ϑ) h_liftDet
    -- The determinants are squares of real numbers, so they equal their norms.
    dsimp only [gramConstant]
    rw [mul_right_comm, ← h_abs]
    simpa using congrArg (fun z : ℂ ↦ (‖z‖ : ℂ)) h_eq
  let stage (j : ℕ) := D.goodLift ((1 : D.MFoldTwist).pow j) j
  have h_stages : (∏ j ∈ Icc 1 D.m, (stage j).normDet ^ 2) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun j hj ↦ pow_ne_zero _ ?_
    have h_inj : Function.Injective (stage j) := by
      let i : D.LiftIndex := ⟨j, mem_Icc.1 hj⟩
      exact (D.singleLift_injective ((1 : D.MFoldTwist).pow j) (j := i)).comp
        (D.GoodForm (D.spaceW j)).injective_subtype
    exact ((stage j).normDet_ne_zero_tfae.out 5 1).mp h_inj
  have h_at_one : (D.Θ 1).normDet ^ 2 =
      gramConstant ^ D.targetDim * ∏ j ∈ Icc 1 D.m, (stage j).normDet ^ 2 := by
    have h := h_factorization 1
    have hq : (1 : D.MFoldTwist).normQ = 1 := by
      simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
    rw [hq, Nat.cast_one, Real.one_rpow, D.prod_quotientRatio_one, one_mul, mul_one] at h
    exact_mod_cast h
  have h_ratio : (D.Θ 1).normDet ^ 2 / (∏ j ∈ Icc 1 D.m, (stage j).normDet ^ 2) =
      gramConstant ^ D.targetDim := (div_eq_iff h_stages).2 h_at_one
  have h_C : C = gramConstant := by
    dsimp only [C, ThetaLift.chainDeterminantFactor]
    rw [h_ratio, Real.pow_rpow_inv_natCast h_gramConstant.le h_target]
  exact ⟨h_C.symm ▸ h_gramConstant, fun ϑ ↦ by
    rw [h_C]
    exact h_factorization ϑ⟩



end

end New.Data

end
