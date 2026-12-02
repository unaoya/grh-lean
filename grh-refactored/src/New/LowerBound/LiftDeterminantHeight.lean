module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.OperatorHeight

/-!
# The cost of one lift: a height bound for Z_j(1)/Z_j(ξ^j)

The comparison operators `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` take lifts to forms orthogonal to the
false lifts. A tight frame of integral tuples writes them as sums of operators of rank one, so they
keep integrality away from `Q` and `U_1` is short (`IsComparisonOperator`). The product
`Z_j (ϑ) det (pr U_ϑ)` depends on the twist `ϑ` only through Hecke values. Eigenvalue bounds control
the denominator of `det (pr U_ϑ)` at `ι` and the conjugates of `det (pr U_1)`; this bounds the
height of `Z_j (1) / Z_j (ξ_ι ^ j)`, for m-fold twists `ξ_ι`.

Notions from other files:
* `D : Data P` fixes a CM field `E = D.E`, weights at its infinite places, a level, and the ranks:
  `m = D.m` lifts, from hermitian spaces `W_j = D.spaceW j` (`1 ≤ j ≤ m`) of rank `r = D.r` to the
  standard definite space `V_j` of rank `r + t`, where `t = D.t = 5 r`. The datum of the lift at a
  twist `ϑ` is `D.descentPair ϑ j`, and its `FormV` is the space of forms on `V_j`.
* `D.goodLift ϑ j` is the lift at the twist `ϑ` on the good forms on `W_j` (the range of the
  idempotent `D.e₀`), with values in the forms on `V_j`. `D.liftDeterminant ξ j`, written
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

@[expose] public section

namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

variable {P : Parameters} {D : Data P}

/-- Assemble the archimedean bound of the fixed denominator and the projection bounds at each
finite place into a height bound for the quotient. -/
private lemma heightLe_det_liftCompression_div {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    {θ : PrimePadicIso → D.MFoldTwist}
    (h_coprime : ∀ ι : PrimePadicIso, (ι.prime : ℕ).Coprime (θ ι).normQ)
    (h_ne : (liftCompression U 1).det ≠ 0) {β : ℕ → ℝ} {B : ℝ}
    (h_local : ∀ ι : PrimePadicIso, D.ClearsProjection ι.iso ((θ ι).powTwist j) j (β ι.prime))
    (h_sum : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → ∑ p ∈ T, β p ≤ B) :
    let d := finrank ℂ (D.GoodForm (D.spaceW j))
    HeightLe (d * (3 * (D.f * D.m * D.b * D.logB ^ 2)) + d * (D.r * B))
      fun ι : PrimePadicIso ↦ (liftCompression U ((θ ι).powTwist j)).det / (liftCompression U 1).det := by
  intro d
  refine HeightLe.of_mul_le (e := fun p : ℕ ↦ d * (D.r * β p)) h_ne
    hU.norm_map_det_liftCompression_le (fun ι ↦ ?_) fun T hT ↦ ?_
  · simpa only [mul_div_cancel₀ _ h_ne] using
      hU.norm_padic_det_liftCompression_le ((θ ι).powTwist j) ι (h_coprime ι) (h_local ι)
  · grw [← mul_sum, ← mul_sum, h_sum T hT]

/-- The logarithmic errors from the comparison determinant and the Hecke-value ratios
for one lift, per dimension. -/
noncomputable def liftDeterminantRatioLogError (D : Data P) : ℝ :=
  (3 * (D.f * D.m * D.b * D.logB ^ 2) + D.r * D.projectionDenominatorLogBudget) +
    (10 * D.m * D.x₁ + D.k * D.mainPairInverseRatioLogError)

/-- The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `HasPrimewiseTwistBounds`, the ratio
`Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d (liftDeterminantRatioLogError - k directionAmount)`.
Here `d = D.targetDim` is the dimension of the good forms, `k = D.k = D.r + 1 - D.m`,
and `directionAmount = D.directionAmount` is the sum over the infinite places `σ`, of
weight `κ = D.weight σ`, of `D.jetSize κ = log κ! + κ log (M / Ω)`, the size of a derivative of
order `κ`, less the prime sum `D.primeSum κ σ` that measures its divisibility. -/
lemma heightLe_liftDeterminant_ratio {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasPrimewiseTwistBounds θ D.regularRatioLogBound
      D.regularProjectionLogBound D.mainPairProjectionPairingLogBound)
    (j : D.LiftIndex) :
    HeightLe (D.targetDim * (D.liftDeterminantRatioLogError - D.k * D.directionAmount))
      fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := by
  -- The ratio is `det (pr U_ξ) / det (pr U_1)` times the `d`-th power of the inverse ratio of
  -- Hecke values.
  have hβ_sum (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
      ∑ p ∈ T, D.regularProjectionLogBound p ≤ D.projectionDenominatorLogBudget :=
    (D.sum_regularProjectionLogBound_le T hT).trans D.regularProjectionLogSumBound_le_projectionDenominatorLogBudget
  rw [D.targetDim_eq_finrank_goodForm_spaceW j]
  obtain ⟨bases, h_bases⟩ := D.exists_shortRowBases
  obtain ⟨L, hL⟩ := exists_gluingLattices j
  have hU : IsComparisonOperator j (comparisonOp (bases := bases) j L) := isComparisonOperator_comparisonOp (bases := bases) (h_bases := h_bases) j L hL
  set d : ℕ := finrank ℂ (D.GoodForm (D.spaceW j))
  let C := comparisonDet j (comparisonOp (bases := bases) j L)
  obtain ⟨hC, h_cancel⟩ := hU.comparisonDet_spec
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2
  let Δ (ϑ : D.Twist) : ℂ := (liftCompression (comparisonOp (bases := bases) j L) ϑ).det
  have h_ratio : ∀ ϑ : D.Twist, heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0 := hU.ratio_ne_zero
  have hΔ_ne (ϑ : D.Twist) : Δ ϑ ≠ 0 :=
    right_ne_zero_of_mul ((h_cancel ϑ).trans_ne (mul_ne_zero hC (pow_ne_zero d (h_ratio ϑ))))
  have h_height : HeightLe (d * (3 * A) + d * (D.r * D.projectionDenominatorLogBudget))
      fun ι : PrimePadicIso ↦ Δ ((θ ι).powTwist j) / Δ 1 :=
    heightLe_det_liftCompression_div (θ := θ) hU hθ.coprime (hΔ_ne 1)
      (fun ι ↦ (hθ.hasDenominatorsLe j ι).clearsProjection) hβ_sum
  refine (h_height.mul ((heightLe_inv_heckeValueProd_div hθ j).pow d)).mono ?_ fun ι ↦ ?_
  · dsimp only [liftDeterminantRatioLogError, A]
    ring_nf
    exact le_rfl
  · set ρ : ℂ := heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1
    have h_twist : D.liftDeterminant (θ ι) j * Δ ((θ ι).powTwist j) = C * ρ ^ d :=
      h_cancel ((θ ι).powTwist j)
    have h_trivial : D.liftDeterminant 1 j * Δ 1 = C := by
      rw [liftDeterminant, mFoldTwist_one_pow]
      exact (h_cancel 1).trans (by simp [C, (div_ne_zero_iff.1 (h_ratio 1)).2])
    have hρ : ρ ≠ 0 := h_ratio ((θ ι).powTwist j)
    have h_eq : D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j =
        Δ ((θ ι).powTwist j) / Δ 1 * ρ⁻¹ ^ d := by
      rw [eq_div_of_mul_eq (hΔ_ne _) h_twist, eq_div_of_mul_eq (hΔ_ne _) h_trivial, inv_pow]
      field [hΔ_ne, pow_ne_zero d hρ]
    rw [h_eq, Pi.mul_apply, Pi.pow_apply]

end New.Data
