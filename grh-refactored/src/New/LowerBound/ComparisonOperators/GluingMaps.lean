module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.GluingMapBounds
public import New.LowerBound.ComparisonOperators.GluedFalseLiftPeriods

/-!
# The first factors and the gluing maps

The first factors `φ″_{ϑ,i}` on `V″` are integral away from `Q` and small for `ϑ = 1`, and their
theta series satisfy `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` with functions `𝖥_i` that do not depend on the twist.
Gluing them to forms on `V°` gives the map `glue_ϑ` to forms on `V_j`. Its adjoint, the period,
satisfies `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`, where `Θ°` does not depend on the twist and is injective,
because products span. The map `glue_ϑ` keeps integrality away from `Q`, is short for `ϑ = 1`, and
takes the image of `Θ°` to forms orthogonal to the false lifts. The comparison operator, an integer
multiple of `glue_ϑ glue_ϑ*`, is built from it in
`New.LowerBound.ComparisonOperators.OperatorHeight`.

In the code `φ″` is `firstFactor`, `Ξ` is `firstFactorPairing`, `𝖥` is `traceDatumCarrierPeriod`, `glue_ϑ` is
`glue j ϑ L` and `Θ°` is `periodLift`. The integer `M` is `D.M`, its factor `ϖ` is `D.piM`, and `Q` is
the set of places of the twist `ϑ`.

Notions from other files:
* `descentPair ϑ j`: the spaces `W_j` and `V_j` with the characters and levels for the twist `ϑ`;
  `untwistedDescentPair j` is its untwisted form. The diagram of the values of the forms on `V″` is
  `μ⁺` (`colsPlus`), that on `V°` is `μ⁻` (`colsMinus`).
* `ChoiceIndex j`: the choices `i`, each a matrix `Λ` with a class `h♭` and constant rows.
* `FirstFactorIndex j` indexes the basis of `V″`, `D.SecondFactorIndex` that of `V°`, and
  `D.SecondFactorClasses` is the set of classes of `U(V°)` at the level `J (ϖ²)`.
* `goodLift ϑ j`: the theta lift `Θ_{j,ϑ}` from good forms on `W_j` to forms on `V_j`.
* `normalizedDescent`: the descent, which sends a form on `V_j` to a function on `U(W_j)` by pairing
  it with the theta kernel over the classes of `U(V_j)`.
* `weylGauge`, `weylNormSq`: the gauge at a place over `p` and the squared norm of a vector in a
  representation given by a diagram.

## Relation to the literature

Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in the
literature in low rank.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee,
Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of
Petersson norms and level-lowering congruences, 2006.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : D.Twist)
variable (L : GluingLattices j)
variable (hL : ∀ s, (splittingV j 1).IsGlued s (L s))

/-! ### The map `Θ°`, the seesaw identity and the false lifts -/

/-- The number `c°_i = M ^ l₁ c_𝗀 #J̄¹ c″` of the choice `i`, with `c_𝗀` the scalar of the lattice,
`J̄¹` the group `congruenceGroup` and `c″ = leftSideSeriesScale j`. It does not depend on the twist. -/
def glueFactor (i : ChoiceIndex j) : ℂ :=
  D.M ^ (splittingV j 1).denominatorExponent * (glueLattice j 1 L i).weilScalar *
    Nat.card (splittingV j 1).congruenceGroup * leftSideSeriesScale j

lemma glueFactor_ne_zero (i : ChoiceIndex j) : glueFactor j L i ≠ 0 := by
  simp [glueFactor, DividedLattice.weilScalar, NeZero.ne, leftSideSeriesScale_ne_zero]

variable (bases : D.ShortRowBases)
variable {c : D.Twist → ℂ}
  (h_series : ∀ (ϑ : D.Twist) (i : ChoiceIndex j) (g : G D.E (D.signsW j)),
    c ϑ * thirdExchangeLeftSide (bases := bases) ϑ j i g = traceDatumCarrierPeriod (bases := bases) j i g)

include hL h_series in
/-- Let `y` be a good form on `W_j` and `ζ` a tuple of forms on `V°`. Take the inner product of `ζ`
with the adjoint of the gluing map `glue j ϑ L` at the theta lift of `y`, and multiply it by
`c ϑ`, the scalar that carries the dependence of the series `firstFactorPairing` on the
twist `ϑ`. The result is the sum over the choices `i` of the number `glueFactor j L i` times the
integral over `U(W_j)` modulo rational points of `y`, the function `traceDatumCarrierPeriod j i` and the pairing of
the copy `i` of `ζ` with the theta kernel of `W_j, V°`. -/
lemma twistFactor_mul_inner_adjoint_glue (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) :
    c ϑ * inner ℂ ζ ((glue (bases := bases) j ϑ L).adjoint (D.goodLift ϑ j y)) =
      ∑ i : ChoiceIndex j, glueFactor j L i *
        ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g * traceDatumCarrierPeriod (bases := bases) j i g *
          thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
            ∂(D.spaceW j).quotMeasure := by
  rw [inner_adjoint_glue_goodLift_eq_sum_integral (bases := bases) j ϑ L hL, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, glueFactor, mul_assoc _ (leftSideSeriesScale j),
    ← integral_const_mul (leftSideSeriesScale j),
    ← integral_const_mul (c ϑ)]
  refine congrArg _ (integral_congr_ae (.of_forall fun g ↦ ?_))
  have h_pairing : c ϑ * firstFactorPairing (bases := bases) j ϑ i g =
      leftSideSeriesScale j * traceDatumCarrierPeriod (bases := bases) j i g := by
    rw [firstFactorPairing_eq_mul_thirdExchangeLeftSide, mul_left_comm, h_series]
  linear_combination
    (y : G D.E (D.signsW j) → ℂ) g * thetaKernelPairing j (fun k ↦ ζ (i, k)) g * h_pairing

/-- The map `Θ°` from the good forms on `W_j` to tuples of forms on `V°` whose copy `i` is
`c°_i ∫ y (g) 𝖥_i (g) θ° (g, ·) dg` (`inner_periodLift`). It is defined as `c′_1 glue_1* Θ_{j,1}`,
the left side of the seesaw identity at the trivial twist, with the third exchange coefficient
`c₁` supplied. -/
def periodLift (c₁ : ℂ) : D.GoodForm (D.spaceW j) →ₗ[ℂ] FormTuple j :=
  c₁ • (glue (bases := bases) j 1 L).adjoint ∘ₗ D.goodLift (1 : D.Twist) j

include hL h_series in
/-- The product of `Θ° y` with a tuple `ζ` is the sum over the choices `i` of `c°_i` times the
integral of `y 𝖥_i` against the pairing of `θ° (g, ·)` with the copy `i` of `ζ`. -/
lemma inner_periodLift (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) :
    inner ℂ ζ (periodLift (bases := bases) j L (c 1) y) = ∑ i : ChoiceIndex j, glueFactor j L i *
      ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g * traceDatumCarrierPeriod (bases := bases) j i g *
        thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
          ∂(D.spaceW j).quotMeasure := by
  simpa [periodLift] using twistFactor_mul_inner_adjoint_glue (bases := bases) j 1 L hL h_series y ζ

include hL h_series in
/-- The seesaw identity `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`: the number `c ϑ` times the
composite of the lift `goodLift` with the adjoint of the gluing map `glue` is the map
`periodLift`, which does not depend on the twist. -/
theorem twistFactor_smul_adjoint_glue_comp :
    c ϑ • (glue (bases := bases) j ϑ L).adjoint ∘ₗ D.goodLift ϑ j = periodLift (bases := bases) j L (c 1) := by
  refine ext fun y ↦ ext_inner_left ℂ fun ζ ↦ ?_
  simpa [inner_periodLift (bases := bases) j L hL h_series, inner_smul_right] using
    twistFactor_mul_inner_adjoint_glue (bases := bases) j ϑ L hL h_series y ζ

include hL h_series in
/-- For a good form `y` on `W_j`, the glued form `glue j ϑ L (periodLift j L (c 1) y)` is orthogonal to the
false lifts at every split place off the level: the forms in the image of `e₀` that are killed by
the Hecke polynomial operator and are orthogonal to the lifts. -/
theorem isOrthogonalToFalseLifts_glue_periodLift (y : D.GoodForm (D.spaceW j)) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      (glue (bases := bases) j ϑ L (periodLift (bases := bases) j L (c 1) y)) := by
  intro w hw hS φ hφ
  -- `⟨φ, glue Θ° y⟩ = ⟨glue* φ, Θ° y⟩` is an integral against the products of the period of `φ`
  -- with the kernels `θ° (g, ·)`, and these vanish.
  rw [← adjoint_inner_left, inner_periodLift (bases := bases) j L hL h_series]
  simp [thetaKernelPairing_adjoint_glue_eq_zero (bases := bases) j ϑ L hφ]

/-! ### Injectivity of `Θ°` -/

include hL h_series in
/-- The map `periodLift j` from good forms on `W_j` to tuples of forms on `V°` is injective. -/
theorem periodLift_injective : Function.Injective (periodLift (bases := bases) j L (c 1)) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦
    eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing (bases := bases) y fun i ζ ↦ ?_
  -- Test `Θ° y = 0` against the tuple that is `ζ` in the copy `i` and zero elsewhere.
  let η : FormTuple j := .toLp 2 (Function.uncurry (Pi.single i ζ))
  have hη (i' : ChoiceIndex j) (c : D.SecondFactorClasses) :
      η (i', c) = if i' = i then ζ c else 0 :=
    formTuple_toLp_single_apply j i i' ζ c
  have h_test := inner_periodLift (bases := bases) j L hL h_series y η
  -- The copies other than `i` contribute nothing.
  rw [hy, inner_zero_right, Fintype.sum_eq_single i fun i' hi' ↦ by
    have h_zero : (fun c : D.SecondFactorClasses ↦ η (i', c)) = 0 := by
      funext c
      simp [hη, hi']
    simp [h_zero, thetaKernelPairing_zero]] at h_test
  -- What is left is `c°_i` times the integral to be shown `0`.
  simpa [hη, glueFactor_ne_zero] using h_test.symm

include hL h_series in
/-- The number `c ϑ` is not `0`, since `Θ° = periodLift j` is injective and there is a
nonzero good form. -/
theorem twistFactor_ne_zero : c ϑ ≠ 0 := by
  intro h_zero
  have h_lift : periodLift (bases := bases) j L (c 1) = 0 := by simp [← twistFactor_smul_adjoint_glue_comp (bases := bases) j ϑ L hL h_series, h_zero]
  exact D.finrank_targetForm_ne_zero <| (D.targetDim_eq_finrank_goodForm_spaceW j).trans <|
    finrank_zero_iff_forall_zero.2 fun y ↦ periodLift_injective (bases := bases) j L hL h_series (by simp [h_lift])


end New.Rows

end
