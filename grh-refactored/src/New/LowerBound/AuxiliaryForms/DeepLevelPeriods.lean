module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PrincipalLevelPeriods
public import New.LowerBound.AuxiliaryForms.QuotientPeriods

/-!
# Periods of Poincaré series of deep level

The rational cosets meeting the level condition are indexed by well-separated last columns.
A packing bound for these columns bounds the error in replacing the period by its identity term.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open MeasureTheory Matrix Set U ComplexConjugate

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- The product over the infinite places `w` of the conjugate of the Flensted-Jensen matrix
coefficient `(l w).dsCoeff` of the doubled parameter `l w`, evaluated at `(α w)⁻¹ * g w * ω w`. -/
noncomputable def New.Exchange.translatedCoeff {E : Type*} {n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (l : NumberField.InfinitePlace E → HCParam s)
    (α ω g : GInf E s) : ℂ :=
  translatedTypeCoefficient l α ω g

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- The kernel of a Poincaré series: the function `φ` of the real part of `g` times the indicator
function of the level `K` at its finite part. -/
noncomputable def New.Exchange.poincareKernel {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (φ : GInf E s → ℂ) (K : Subgroup (Gf E n)) (g : G E s) : ℂ :=
  poincareLevelKernel φ K g

@[inherit_doc AutomorphicForm.sliceConst]
noncomputable def New.Exchange.sliceConst := @AutomorphicForm.sliceConst

@[inherit_doc AutomorphicForm.norm_dsCoeff_translate_le]
alias New.Exchange.norm_dsCoeff_translate_le := AutomorphicForm.norm_dsCoeff_translate_le

@[inherit_doc AutomorphicForm.integrable_translatedTypeCoefficient_and_integral_norm_le]
alias New.Exchange.integrable_translatedCoeff_and_integral_norm_le := AutomorphicForm.integrable_translatedTypeCoefficient_and_integral_norm_le

@[inherit_doc AutomorphicForm.integrable_mul_indicator]
alias New.Exchange.integrable_mul_indicator := AutomorphicForm.integrable_mul_indicator

@[inherit_doc AutomorphicForm.integral_norm_mul_indicator]
alias New.Exchange.integral_norm_mul_indicator := AutomorphicForm.integral_norm_mul_indicator

@[inherit_doc AutomorphicForm.integral_mul_indicator_mul_eq_smul_realConv]
alias New.Exchange.integral_mul_indicator_mul_eq_smul_realConv := AutomorphicForm.integral_mul_indicator_mul_eq_smul_realConv

@[inherit_doc AutomorphicForm.poincareLevelKernel_mul_inlLine]
alias New.Exchange.poincareKernel_mul_inlLine := AutomorphicForm.poincareLevelKernel_mul_inlLine

@[inherit_doc AutomorphicForm.integral_norm_poincareLevelKernel_le]
alias New.Exchange.integral_norm_poincareKernel_le := AutomorphicForm.integral_norm_poincareLevelKernel_le

@[inherit_doc AutomorphicForm.tsum_div_norm_pow_le_of_separated]
alias New.Exchange.tsum_div_norm_pow_le_of_separated := AutomorphicForm.tsum_div_norm_pow_le_of_separated

@[inherit_doc AutomorphicForm.norm_poincare_period_sub_le]
alias New.Exchange.norm_poincare_period_sub_le := AutomorphicForm.norm_poincare_period_sub_le
