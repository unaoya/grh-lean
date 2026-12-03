module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.OperatorHeight

/-!
# Normalized reciprocal of a single lift determinant

The comparison operators `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` take lifts to forms orthogonal to the
false lifts. A tight frame of integral tuples writes them as sums of operators of rank one, so they
keep integrality away from `Q` and `U_1` is short (`IsComparisonOperator`). The product
`Z_j (ϑ) det (pr U_ϑ)` depends on the twist `ϑ` only through Hecke values. Eigenvalue bounds control
the denominator of `det (pr U_ϑ)` at `ι` and the conjugates of `det (pr U_1)`, giving the two
bounds for the normalized reciprocal.

Notions from other files:
* `D : Data P` fixes a CM field `E = D.E`, weights at its infinite places, a level, and the ranks:
  `m = D.m` lifts, from hermitian spaces `W_j = D.spaceW j` (`1 ≤ j ≤ m`) of rank `r = D.r` to the
  standard definite space `V_j` of rank `r + t`, where `t = D.t = 5 r`. The datum of the lift at a
  twist `ϑ` is `D.descentPair ϑ j`, and its `FormV` is the space of forms on `V_j`.
* `D.goodLift ϑ j` is the lift at the twist `ϑ` on the good forms on `W_j` (the range of the
  idempotent `D.e₀`), with values in the forms on `V_j`. `D.singleLiftDeterminant (ξ.pow j) j`, written
  `Z_j (ξ ^ j)` for an m-fold twist `ξ`, is, at `ϑ = ξ ^ j`, the Gram determinant of this lift.
* `IsOrthogonalToFalseLifts O D.e₀ Z φ` says that the form `φ` is orthogonal to the false lifts: the
  forms that satisfy the conditions on a lift from `D.e₀` and lie in `Z`, here the complement of the
  lifts.
* `glue j ϑ L` is the gluing map `glue_ϑ` from tuples of forms on `V°` (`FormTuple j`) to forms on
  `V_j`. The period map `periodLift j L c₁` is `c₁` times the adjoint of gluing after the lift at
  the trivial twist, for a lattice family `L` and a third-exchange coefficient `c₁`.
  Here `V°` is the standard definite space with basis `D.SecondFactorIndex`.
* `heckeValueProd j ϑ` is a product of three real numbers `Exchange.lValueProd` (norms of places
  times squared moduli of partial Hecke `L`-values at integers), for the three characters of
  `exchangePair j` twisted by `ϑ` or its inverse.

## Relation to the literature

Bounding the norm of a lift by an integral form and a congruence denominator is known in the
literature for one eigenform.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; X. Zhang,
Special L-values and Selmer groups of Siegel modular forms of genus 2, 2018; Hida, Congruences of
cusp forms and special values of their zeta functions, 1981.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open ProductFormula

namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

variable {P : Parameters} {D : Data P}

/-- The logarithmic errors from the comparison determinant and the Hecke-value ratios
for one lift, per dimension. -/
noncomputable def liftDeterminantRatioLogError (D : Data P) : ℝ :=
  (3 * (D.f * D.m * D.b * D.logB ^ 2) + D.r * D.projectionDenominatorLogBudget) +
    (10 * D.m * D.x₁ + D.k * D.mainPairInverseRatioLogError)

/-- The normalized reciprocal of a single lift is
`(liftCompression U ϑ).det * normalizedHeckeValueReciprocal j G ϑ ^ D.targetDim`. -/
noncomputable def normalizedLiftVolumeReciprocal (j : D.LiftIndex)
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV)
    (G : ↥(heckeMainIndices D) → D.Twist → ℂ) (ϑ : D.Twist) : ℂ :=
  (liftCompression U ϑ).det * normalizedHeckeValueReciprocal j G ϑ ^ D.targetDim

/-- Multiplying the reciprocal by the squared lift determinant cancels the twist dependence. -/
lemma normalizedLiftVolumeReciprocal_mul_normDet_sq (j : D.LiftIndex)
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV}
    (hU : IsComparisonOperator j U) (G : ↥(heckeMainIndices D) → D.Twist → ℂ)
    (hG : ∀ (a : ↥(heckeMainIndices D)) (ϑ : D.Twist),
      G a ϑ * (heckeMainPair j a).ratio ϑ = G a 1) (ϑ : D.Twist) :
    normalizedLiftVolumeReciprocal j U G ϑ * ((D.goodLift ϑ j).normDet : ℂ) ^ 2 =
      comparisonDet j U * (∏ a ∈ (heckeMainIndices D).attach, G a 1) ^ (2 * D.targetDim) := by
  have h_one : heckeValueProd j 1 ≠ 0 := (div_ne_zero_iff.1 (hU.ratio_ne_zero 1)).2
  have h_hecke : normalizedHeckeValueReciprocal j G ϑ * (heckeValueProd j ϑ / heckeValueProd j 1) =
      (∏ a ∈ (heckeMainIndices D).attach, G a 1) ^ 2 := by
    rw [← mul_div_assoc, normalizedHeckeValueReciprocal_mul_heckeValueProd j G hG,
      mul_div_cancel_right₀ _ h_one]
  have h_comparison :
      ((D.goodLift ϑ j).normDet : ℂ) ^ 2 * (liftCompression U ϑ).det =
        comparisonDet j U * (heckeValueProd j ϑ / heckeValueProd j 1) ^ D.targetDim := by
    simpa only [← D.targetDim_eq_finrank_goodForm_spaceW j] using hU.comparisonDet_spec.2 ϑ
  calc _ = (((D.goodLift ϑ j).normDet : ℂ) ^ 2 * (liftCompression U ϑ).det) *
        normalizedHeckeValueReciprocal j G ϑ ^ D.targetDim := by
        unfold normalizedLiftVolumeReciprocal
        ac_rfl
    _ = comparisonDet j U * (normalizedHeckeValueReciprocal j G ϑ *
        (heckeValueProd j ϑ / heckeValueProd j 1)) ^ D.targetDim := by
        rw [h_comparison, mul_assoc, mul_comm ((heckeValueProd j ϑ / heckeValueProd j 1) ^ D.targetDim),
          ← mul_pow]
    _ = _ := by rw [h_hecke, ← pow_mul]

lemma normalizedLiftVolumeReciprocal_one_ne_zero (j : D.LiftIndex)
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV}
    (hU : IsComparisonOperator j U) (G : ↥(heckeMainIndices D) → D.Twist → ℂ)
    (hG : ∀ (a : ↥(heckeMainIndices D)) (ϑ : D.Twist),
      G a ϑ * (heckeMainPair j a).ratio ϑ = G a 1)
    (hG_ne : ∀ a : ↥(heckeMainIndices D), G a 1 ≠ 0) :
    normalizedLiftVolumeReciprocal j U G 1 ≠ 0 := by
  have h_prod : (∏ a ∈ (heckeMainIndices D).attach, G a 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun a _ ↦ hG_ne a
  exact left_ne_zero_of_mul ((normalizedLiftVolumeReciprocal_mul_normDet_sq j hU G hG 1).trans_ne
    (mul_ne_zero hU.comparisonDet_spec.1 (pow_ne_zero _ h_prod)))

/-- The archimedean bound for the normalized lift reciprocal, with the trivial twist throughout. -/
lemma norm_map_normalizedLiftVolumeReciprocal_one_le (j : D.LiftIndex)
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV}
    (hU : IsComparisonOperator j U) {G : ↥(heckeMainIndices D) → D.Twist → ℂ}
    {α : ℝ} (σ : ℂ ≃+* ℂ) (hG : ∀ a : ↥(heckeMainIndices D), ‖σ (G a 1)‖ ≤ exp α) :
    ‖σ (normalizedLiftVolumeReciprocal j U G 1)‖ ≤
      exp (D.targetDim * (3 * (D.f * D.m * D.b * D.logB ^ 2) + D.k * α)) := by
  have h_det := hU.norm_map_det_liftCompression_le σ
  rw [← D.targetDim_eq_finrank_goodForm_spaceW j] at h_det
  have h_value := norm_map_normalizedHeckeValueReciprocal_one_le j σ hG
  rw [normalizedLiftVolumeReciprocal, map_mul, norm_mul, map_pow, norm_pow]
  calc _ ≤ exp (D.targetDim * (3 * (D.f * D.m * D.b * D.logB ^ 2))) *
        exp (D.k * α) ^ D.targetDim := by gcongr
    _ = _ := by
      rw [← exp_nat_mul, ← exp_add, mul_add]

/-- At one place and one allowed twist, combine the projection bound and the Hecke bound. -/
lemma norm_padic_normalizedLiftVolumeReciprocal_le (j : D.LiftIndex)
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV}
    (hU : IsComparisonOperator j U) {G : ↥(heckeMainIndices D) → D.Twist → ℂ}
    (ι : PrimePadicIso) (ϑ : D.Twist) (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ)
    {β a ρ : ℝ} (h_clears : D.ClearsProjection ι.iso ϑ j β)
    (hG : ∀ b : ↥(heckeMainIndices D), ‖ι.iso (G b ϑ)‖ ≤ exp a)
    (h_ram : ∀ b ∈ lowerExchangeRatioIndices D,
      ‖ι.iso ((exchangePairAtPoint j b).ratio ϑ (heckeRatioSign b))⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (normalizedLiftVolumeReciprocal j U G ϑ)‖ ≤
      exp (D.targetDim * (D.r * β + D.k * a + 10 * D.m * ρ)) := by
  have h_det := hU.norm_padic_det_liftCompression_le ϑ ι hϑ h_clears
  rw [← D.targetDim_eq_finrank_goodForm_spaceW j] at h_det
  have h_value := norm_padic_normalizedHeckeValueReciprocal_le j ι ϑ hϑ hG h_ram
  rw [normalizedLiftVolumeReciprocal, map_mul, norm_mul, map_pow, norm_pow]
  calc _ ≤ exp (D.targetDim * (D.r * β)) * exp (D.k * a + 10 * D.m * ρ) ^ D.targetDim := by gcongr
    _ = _ := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      ring

end New.Data
