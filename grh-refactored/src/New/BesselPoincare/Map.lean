module

public import KeyTheorems.PoincareMap.Map
public import New.BesselPoincare.LevelAndVolume
public import New.AutomorphicForm.PoincareMap
public import New.AutomorphicForm.FormSpaces.GoodProjection

/-!
# The Poincaré map at the chosen Bessel average

The point and linear form of the normalized local averages identify the
Bessel period with the general Poincaré series.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace New.Data

open MeasureTheory Matrix DiscreteSeries

variable {P : Parameters} (D : Data P)

/-- The vector of the local average forming the Bessel function at `v`.
The former name `besselPeriodVector` referred to the use of this vector in the period. -/
noncomputable def besselAverageVector (v : D.Φ) : EuclideanSpace ℂ (D.filling.besselSystem v).Index :=
  unitarySchurVector (𝔰 := D.shape) (fun _ : Unit ↦ D.columnCount v) (besselValueParameter D.shape (D.columnCount v))

/-- The scalar used to normalize the local Bessel average.
The former name `besselPeriodScale` referred to the normalization in the period formula. -/
noncomputable def localBesselAverageNormalization (v : D.Φ) : ℝ :=
  letI : SignFrame D.shape.J₁ (D.signsY 0 ·) := D.unitarySignFrameY.toSignFrame
  besselAverageNormalization (ε := D.signsY 0) (D.paramW v) (D.filling.besselSystem v).rep
    (D.besselAveragePoint v) (D.besselAverageVector v)

/-- At the place `v`, the integrand of the local Bessel average is integrable, and its integral
multiplied by `D.localBesselAverageNormalization v` is the full Bessel function. -/
lemma besselPeriodAverage_spec (v : D.Φ) (y : D.shape.G₁) :
    letI : SignFrame D.shape.J₁ (D.signsY 0 ·) := D.unitarySignFrameY.toSignFrame
    Integrable (besselIntegrand (ε := D.signsY 0) (D.paramW v) (D.filling.besselSystem v).rep
      (D.besselAveragePoint v) (D.besselAverageVector v) y) D.shape.besselGraphMeasure ∧
    (D.filling.besselSystem v).besselFn .full y = D.localBesselAverageNormalization v •
      besselAverage (ε := D.signsY 0) (D.paramW v) (D.filling.besselSystem v).rep
        (D.besselAveragePoint v) (D.besselAverageVector v) y := by
  let frame : SignFrame D.shape.J₁ (D.signsY 0 ·) := D.unitarySignFrameY.toSignFrame
  have : IsHermitianInvolution D.shape.J₁ := RealPlace.isHermitianInvolution_J₁
  have h_cont := (unitarySchurRep_spec (𝔰 := D.shape) (besselValueParameter_spec D.shape (D.columnCount v))).2.2.1
  let l : HCParam (n := D.shape.BesselIndex) (D.signsY 0 ·) :=
    toHCParam (D.signsY 0 ·) (D.paramW v)
  have h_gap : l.HasLargeGap (D.r ^ 7) :=
    (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  exact ⟨integrable_besselIntegrand (D.besselAveragePoint v) h_cont
    (unitarySchurVector_norm (𝔰 := D.shape) (besselValueParameter_spec D.shape (D.columnCount v)))
    h_gap y, rfl⟩

/-- The tuple `D.besselAveragePoint` of local Bessel points, pulled back along
`D.filling_fits.realHomeomorph` to the real points of the graded space. -/
def besselPoint : GInf D.E (D.signsY 0) := D.filling_fits.realHomeomorph.symm D.besselAveragePoint

/-- The Bessel-average functional built from `D.localBesselAverageNormalization` and
`D.besselAverageVector`, scaled by `vol J / classIntegralFactor`. Here `J` is the principal level
and `classIntegralFactor` is the Haar comparison times the volume of the finite Bessel subgroup
at level `J`. -/
def besselForm : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ :=
  D.filling_fits.besselPeriodFunctional D.localBesselAverageNormalization D.besselAverageVector

/-- The map `poincareAt` for `D.besselPoint` and `D.besselForm` sends a source form to the
Poincaré series with coefficients `D.sourceFormCoords` of that form. -/
theorem poincareAt_besselPoint_besselForm :
    D.poincareAt D.besselPoint D.besselForm =
      D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap := by
  let g := D.besselPoint
  let t := D.besselForm
  -- Both forms have the same inner product, the Bessel period, with every form `y`.
  have hj_genericConst : WeilData.j * (D.gradingY 0).genericConst =
      -(D.filling.M * D.filling.deltaE : D.E)⁻¹ := by
    have hj_ne_zero : (WeilData.j : D.E) ≠ 0 := WeilData.j_ne_zero
    simp [gradingY, filling, M, field]
  have h_period := D.filling_fits.integral_poincareSeries_eq_period_of_average
    D.localBesselAverageNormalization D.besselAveragePoint D.besselAverageVector
    (fun v y ↦ (D.besselPeriodAverage_spec v y).1)
    (fun v y ↦ (D.besselPeriodAverage_spec v y).2) hj_genericConst
  refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ ?_
  -- `D.sourceFormCoords φ` are the coordinates of the translate `ψ` of `φ` by the central element
  -- `D.latticeScale 0`; translating back by its inverse gives `φ`.
  let ψ : D.SourceForm := D.centralRep (D.latticeScale 0) φ
  have h_back : algFormRep D.columnCount 0 (scalarFin (D.X 0) (D.latticeScale 0))⁻¹ ψ.1 = φ.1 :=
    (algFormRep D.columnCount 0).inv_self_apply _ φ.1
  let f : UnitaryGroups.G D.E (D.signsY 0) → ℂ := y.1
  have hf_form : (D.spaceY 0).IsForm (typeKernel D.paramW (D.signsY 0)) f := y.1.2
  have hf_level : HasLevel (star f) D.filling.stdPrincipalLevel.toSubgroup := by
    intro k hk x
    have h_fix : f (x * (1, k)) = f x :=
      (congrFun (congrArg Subtype.val (y.2 ⟨k, hk⟩)) x).trans (by simp [f])
    exact congrArg star h_fix
  calc inner ℂ y (D.poincareAt g t φ)
      = ∫ r : (D.gradingY 0).besselGroup, (D.gradingY 0).sourceFn t φ.1 r *
          star f (r.1 * (g, 1)) ∂(D.gradingY 0).besselMeasure := D.inner_poincareAt g t φ y
    _ = ∫ x : UnitaryGroups.G D.E (D.signsY 0), (star f *
          D.filling_fits.poincareSeries (D.sourceFormCoords φ)) x
          ∂(D.spaceY 0).Γ.quotMeasure := by
        rw [← h_back]
        exact (h_period ψ hf_form.conj hf_level).symm
    _ = inner ℂ y (D.filling_fits.poincareMap (D.sourceFormCoords φ)) := by
        rw [← D.filling_fits.coe_poincareMap]
        rfl

/-- The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a
source form to the form on `Y₀` that represents its Bessel period, which for this choice is the
Poincaré series of the Bessel function. -/
def poincare : D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) :=
  D.poincareAt D.besselPoint D.besselForm

/-- The Poincaré map sends a source form `φ` to the Poincaré series of the Bessel function with the
coefficients `D.sourceFormCoords φ`, the values at the class representatives of the central
translate of `φ` by `D.latticeScale 0`. -/
theorem poincare_eq_poincareMap_comp :
    D.poincare = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap :=
  D.poincareAt_besselPoint_besselForm

end New.Data

end
