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
  Here `V°` is the standard definite space with basis `Exchange.SecondFactorIndex`.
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

namespace ThetaLift

open Module LinearMap Finset

/-- The Gram determinant cancels the twisted Hecke comparison in the normalized
reciprocal of a lift with signed critical pairs. The resulting factor uses the
reference pairing and the main-pair test values at the trivial twist. -/
lemma normalizedLiftVolumeReciprocal_mul_normDet_sq
    {E X V : Type} [Field E] [CMType E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {levelModulus pointUpper m k : ℕ} {weightUpper : ℝ} {M : Set (FinPlace E)}
    (pairs : Option ℤˣ → ClassField.CriticalPair E M pointUpper weightUpper)
    (h_points : ∀ i, (pairs i).z = i.elim (mainPairPoint m k) (signPoint m))
    (ϑ : ClassField.Twist E levelModulus) (h_finite : M.Finite)
    (h_disjoint : Disjoint M (ϑ.Q : Set (FinPlace E)))
    (G : ↥(heckeMainIndices m k) → ClassField.Twist E levelModulus → ℂ)
    (hG : ∀ a, G a ϑ * ((pairs none).lowerPoint a).ratio ϑ.toTameChar = G a 1)
    (lift : X →ₗ[ℂ] V) (h_inj : Function.Injective lift)
    (T : End ℂ V) (A : End ℂ X) :
    let base : ℂ := ∏ i : Option ℤˣ, (lValueProd M (pairs i).character⁻¹ (pairs i).z : ℝ)
    let twisted : ℂ := ∏ i : Option ℤˣ, (lValueProd (M ∪ ϑ.Q)
        ((pairs i).character * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (pairs i).z : ℝ)
    base ≠ 0 →
    (∀ x y, inner ℂ (lift x) (T (lift y)) = twisted / base * inner ℂ x (A y)) →
    normalizedLiftVolumeReciprocal lift T ϑ.toAutChar M ϑ.Q
      (LiftHeckeFactors.ofSignedCriticalPairs pairs (fun i ↦ G i ϑ) (lowerExchangeRatioIndices m)) *
        (lift.normDet : ℂ) ^ 2 =
      A.det * (∏ i ∈ (heckeMainIndices m k).attach, G i 1) ^ (2 * finrank ℂ X) := by
  intro base twisted h_base h_inner
  let R := ClassField.normalizedHeckeValueReciprocal (heckeMainIndices m k).attach
    (lowerExchangeRatioIndices m) (fun a ↦ (pairs none).lowerPoint a)
    (fun b ↦ (pairs b.1).lowerPoint b.2) (fun b ↦ b.1.getD 1)
    ϑ (ClassField.twistModulusNormExponent pairs) (fun a _ ↦ G a)
  have h_cancel : R * twisted = (∏ a ∈ (heckeMainIndices m k).attach, G a 1) ^ 2 * base :=
    ClassField.CriticalPair.normalizedHeckeValueReciprocal_mul_exchangeProd
      m k pairs h_points ϑ h_finite h_disjoint G hG
  have h_ratio : R * (twisted / base) = (∏ a ∈ (heckeMainIndices m k).attach, G a 1) ^ 2 := by
    rw [← mul_div_assoc, h_cancel, mul_div_cancel_right₀ _ h_base]
  rw [pow_mul]
  simpa only [R, normalizedLiftVolumeReciprocal, LiftHeckeFactors.ofSignedCriticalPairs,
    ClassField.normalizedHeckeValueReciprocal, ClassField.CriticalPair.ratio,
    ClassField.TameChar.normQ, Finset.attach_eq_univ] using
    MatrixAlgebra.det_compressToRange_mul_pow_mul_normDet_sq lift h_inj T A h_inner h_ratio

/-- Every lower factor of a signed critical-pair family is evaluated at a
nonzero untwisted L-value. -/
lemma LiftHeckeFactors.lower_lValue_ne_zero_ofSignedCriticalPairs
    {E A : Type} [Field E] [CMType E] {M : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ}
    (pairs : Option ℤˣ → CriticalPair E M pointUpper weightUpper)
    (main : A → ℂ) (lower : Finset (Σ _ : Option ℤˣ, ℕ)) (hM : M.Finite) :
    let H := LiftHeckeFactors.ofSignedCriticalPairs pairs main lower
    ∀ i ∈ H.lower, (H.pair i).1⁻¹.L M (H.pair i).2 ≠ 0 := by
  intro _ i _
  let p := (pairs i.1).lowerPoint i.2
  exact p.hasWeight.inv.L_ne_zero hM (neg_ne_zero.2 p.neg_negWeight_ne_zero) p.one_le_cast_z

/-- For the trivial twist, only the main Hecke factors remain in the normalized
reciprocal, since the remaining ratios at that twist equal one. -/
lemma normalizedLiftVolumeReciprocal_one_eq
    {E X V A B : Type} [Field E] [CMType E] [Fintype A]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : X →ₗ[ℂ] V) (T : End ℂ V) (M : Set (FinPlace E)) (H : LiftHeckeFactors E A B)
    (h_lower : ∀ i ∈ H.lower, (H.pair i).1⁻¹.L M (H.pair i).2 ≠ 0) :
    normalizedLiftVolumeReciprocal u T 1 M ∅ H =
      (MatrixAlgebra.compressToRange u T).det * ((∏ i, H.main i) ^ 2) ^ finrank ℂ X := by
  have h_ratios : (∏ i ∈ H.lower,
      (((H.pair i).1.lValueNormRatio 1 M ∅ (H.pair i).2 : ℝ) : ℂ)⁻¹) = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    simp [ClassField.AutChar.lValueNormRatio, h_lower i hi]
  rw [normalizedLiftVolumeReciprocal]
  simp only [prod_empty, Nat.cast_one, one_pow, inv_one, one_mul, one_zpow, Finset.coe_empty,
    h_ratios, mul_one]

/-- At the trivial twist, the normalized reciprocal is nonzero when the
comparison pairing is nonzero on each nonzero vector and the main factors
are nonzero. -/
lemma normalizedLiftVolumeReciprocal_one_ne_zero
    {E X V A B : Type} [Field E] [CMType E] [Fintype A]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : X →ₗ[ℂ] V) (T : End ℂ V) (M : Set (FinPlace E)) (H : LiftHeckeFactors E A B)
    (h_inj : Function.Injective u)
    (h_inner : ∀ x : X, x ≠ 0 → inner ℂ (u x) (T (u x)) ≠ 0)
    (h_main : ∀ i, H.main i ≠ 0)
    (h_lower : ∀ i ∈ H.lower, (H.pair i).1⁻¹.L M (H.pair i).2 ≠ 0) :
    normalizedLiftVolumeReciprocal u T 1 M ∅ H ≠ 0 := by
  rw [normalizedLiftVolumeReciprocal_one_eq u T M H h_lower]
  exact mul_ne_zero (MatrixAlgebra.det_compressToRange_ne_zero_of_inner_ne_zero u h_inj T h_inner)
    (pow_ne_zero _ (pow_ne_zero _ (prod_ne_zero_iff.2 fun i _ ↦ h_main i)))

end ThetaLift

namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

variable {P : Parameters} {D : Data P}

/-- The archimedean logarithmic bound for the comparison operator is
`3 * (D.f * D.m * D.b * D.logB ^ 2)`. -/
noncomputable abbrev comparisonOperatorArchLogBound (D : Data P) : ℝ :=
  3 * (D.f * D.m * D.b * D.logB ^ 2)

/-- The logarithmic errors from the comparison determinant and the Hecke-value ratios
for one lift, per dimension. -/
noncomputable def liftDeterminantRatioLogError (D : Data P) : ℝ :=
  (D.comparisonOperatorArchLogBound + D.r * D.projectionDenominatorLogBudget) +
    (10 * D.m * D.x₁ + D.k * D.mainPairInverseRatioLogError)

end New.Data
