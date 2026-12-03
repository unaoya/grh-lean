module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.OperatorHeight
public import AutomorphicTheory.ThetaLift.Chains.VolumeReciprocal

/-!
# Normalized reciprocal of a single lift determinant

The comparison operators `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` take lifts to forms orthogonal to the
false lifts. A tight frame of integral tuples writes them as sums of operators of rank one, so they
keep integrality away from `Q` and `U_1` is short. The product
`Z_j (ϑ) det (pr U_ϑ)` depends on the twist `ϑ` only through Hecke values. Eigenvalue bounds control
the denominator of `det (pr U_ϑ)` at `ι` and the conjugates of `det (pr U_1)`, giving the two
bounds for the normalized reciprocal.

Notions from other files:
* `D : Data P` fixes a CM field `E = D.E`, weights at its infinite places, a level, and the ranks:
  `m = D.m` lifts, from hermitian spaces `W_j = D.spaceW j` (`1 ≤ j ≤ m`) of rank `r = D.r` to the
  standard definite space `V_j` of rank `r + t`, where `t = D.t = 5 r`. The datum of the lift at a
  twist `ϑ` is `D.descentPair ϑ j`, and its `FormV` is the space of forms on `V_j`.
* `D.goodLift ϑ j` is the lift at the twist `ϑ` on the good forms on `W_j` (the range of the
  idempotent `D.e₀`), with values in the forms on `V_j`. Its Gram determinant is
  `((D.goodLift ϑ j).normDet : ℂ) ^ 2`.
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

/-- The signed exchange characters, evaluation points, and main-pair test
values for the normalized reciprocal at a given lift and twist. -/
noncomputable def liftHeckeFactors (j : D.LiftIndex) (ϑ : D.Twist)
    (G : ↥(heckeMainIndices D) → D.Twist → ℂ) :
    ThetaLift.LiftHeckeFactors D.E ↥(heckeMainIndices D) (Σ _ : Option ℤˣ, ℕ) where
  exponent := heckeRatioExponent j
  main a := G a ϑ
  lower := lowerExchangeRatioIndices D
  pair b :=
    let p := (exchangePair j b.1).lowerPoint b.2
    (p.character, p.z)
  sign b := b.1.getD 1

/-- The normalized reciprocal of a good lift at its twist. -/
noncomputable def normalizedLiftVolumeReciprocal (j : D.LiftIndex) (ϑ : D.Twist)
    (T : End ℂ (D.descentPair ϑ j).FormV) (G : ↥(heckeMainIndices D) → D.Twist → ℂ) : ℂ :=
  ThetaLift.normalizedLiftVolumeReciprocal (D.goodLift ϑ j) T ϑ.toAutChar
    {w : FinPlace D.E | D.IsChosen w} ϑ.Q (liftHeckeFactors j ϑ G)

/-- The same reciprocal with its Hecke part named separately. -/
lemma normalizedLiftVolumeReciprocal_eq (j : D.LiftIndex) (ϑ : D.Twist)
    (T : End ℂ (D.descentPair ϑ j).FormV) (G : ↥(heckeMainIndices D) → D.Twist → ℂ) :
    normalizedLiftVolumeReciprocal j ϑ T G =
      (MatrixAlgebra.compressToRange (D.goodLift ϑ j) T).det *
        normalizedHeckeValueReciprocal j G ϑ ^ finrank ℂ (D.GoodForm (D.spaceW j)) := by
  rw [normalizedLiftVolumeReciprocal, ThetaLift.normalizedLiftVolumeReciprocal,
    normalizedHeckeValueReciprocal, Finset.attach_eq_univ]
  rfl

/-- Multiplying the reciprocal by the squared lift determinant cancels the twist dependence. -/
lemma normalizedLiftVolumeReciprocal_mul_normDet_sq (j : D.LiftIndex)
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV}
    (G : ↥(heckeMainIndices D) → D.Twist → ℂ)
    (hG : ∀ (a : ↥(heckeMainIndices D)) (ϑ : D.Twist),
      G a ϑ * ((exchangePair j none).lowerPoint a).ratio ϑ = G a 1) (ϑ : D.Twist)
    (h_one : heckeValueProd j 1 ≠ 0)
    (h_inner : ∀ y' y : D.GoodForm (D.spaceW j),
      inner ℂ (D.goodLift ϑ j y') (U ϑ (D.goodLift ϑ j y)) =
        heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ y' (untwistedComparison j U y)) :
    normalizedLiftVolumeReciprocal j ϑ (U ϑ) G * ((D.goodLift ϑ j).normDet : ℂ) ^ 2 =
      (untwistedComparison j U).det *
        (∏ a ∈ (heckeMainIndices D).attach, G a 1) ^ (2 * D.targetDim) := by
  have h_hecke : normalizedHeckeValueReciprocal j G ϑ * (heckeValueProd j ϑ / heckeValueProd j 1) =
      (∏ a ∈ (heckeMainIndices D).attach, G a 1) ^ 2 := by
    rw [← mul_div_assoc, normalizedHeckeValueReciprocal_mul_heckeValueProd j G hG,
      mul_div_cancel_right₀ _ h_one]
  rw [normalizedLiftVolumeReciprocal_eq, D.targetDim_eq_finrank_goodForm_spaceW j, pow_mul]
  exact MatrixAlgebra.det_compressToRange_mul_pow_mul_normDet_sq (D.goodLift ϑ j)
    (by simp [singleLift_injective]) (U ϑ) (untwistedComparison j U) h_inner h_hecke

end New.Data
