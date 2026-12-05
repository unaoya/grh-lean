module

public import KeyTheorems.PoincareMap.Map
public import New.BesselPoincare.LevelAndVolume
public import KeyTheorems.PoincareMap.Series.BesselPeriodInputs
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

namespace PoincareMap.BesselSeriesData.MatchesGradedSpace

open MeasureTheory Matrix UnitaryGroups

/-- The local Bessel averages give a Riesz representative equal to the Poincaré
series in the Bessel coordinates of the centrally translated source form. -/
theorem rieszMap_besselPeriodOn_eq_poincareMap_comp
    {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [S.HasLevelAndSizeBounds]
    {ε : 𝔰.BesselIndex → ℤˣ} [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε]
    {l : NumberField.InfinitePlace E → HCParam ε}
    {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
    {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)}
    {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}
    [h_dim : FiniteDimensional ℂ (levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel)]
    (z : unitary (𝔸f E))
    (h : S.MatchesGradedSpace V l kw Y (scalarFin 𝔰.κ z)⁻¹ fitScale fitChange)
    (A : (v : NumberField.InfinitePlace E) → BesselAverageData (S.besselSystem v) (l v))
    (hj : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    let period := h.besselPeriodInputs A
    rieszMap (Y.besselPeriodOn (odd_two_mul_add_one _)
      (levelSpace (algFormRep kw 0) S.sourceLevel)
      (levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel) period.1 period.2) =
      h.poincareMap ∘ₗ (h.translatedSourceFormCoords z).toLinearMap := by
  intro period
  have h_period := h.integral_poincareSeries_eq_period_of_average
    (fun v ↦ (A v).normalization) (fun v ↦ (A v).point) (fun v ↦ (A v).vector)
    (fun v y ↦ ((A v).spec y).1) (fun v y ↦ ((A v).spec y).2) hj
  refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ ?_
  let ψ : levelSpace (algFormRep kw 0) S.sourceLevel := algFormCentralRep z φ
  have h_back : algFormRep kw 0 (scalarFin 𝔰.κ z)⁻¹ ψ.1 = φ.1 :=
    (algFormRep kw 0).inv_self_apply _ φ.1
  let f : UnitaryGroups.G E ε → ℂ := y.1
  have hf_form : V.IsForm (typeKernel l ε) f := y.1.2
  have hf_level : HasLevel (star f) S.stdPrincipalLevel.toSubgroup := by
    intro k hk x
    have h_fix : f (x * (1, k)) = f x :=
      (congrFun (congrArg Subtype.val (y.2 ⟨k, hk⟩)) x).trans (by simp [f])
    exact congrArg star h_fix
  calc
    _ = ∫ r : Y.besselGroup, Y.sourceFn period.2 φ.1 r *
          star f (r.1 * (period.1, 1)) ∂Y.besselMeasure :=
      AutomorphicForm.inner_rieszMap _ φ y
    _ = ∫ x : UnitaryGroups.G E ε, (star f * h.poincareSeries (h.translatedSourceFormCoords z φ)) x
          ∂V.Γ.quotMeasure := by
      rw [← h_back]
      exact (h_period ψ hf_form.conj hf_level).symm
    _ = _ := by
      rw [← h.coe_poincareMap]
      rfl

end PoincareMap.BesselSeriesData.MatchesGradedSpace

/-! ## Standard data -/

namespace New.Data

open MeasureTheory Matrix DiscreteSeries

variable {P : Parameters} (D : Data P)

/-- The Poincaré map at the point and functional determined by the local averages: it sends a
source form to the form on `Y₀` that represents its Bessel period, which for this choice is the
Poincaré series of the Bessel function. -/
def poincare : D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) :=
  let period := D.filling_fits.besselPeriodInputs (fun v ↦ (D.besselSystemWithAverage v).2)
  D.poincareAt period.1 period.2

/-- The Poincaré map sends a source form `φ` to the Poincaré series of the Bessel function with the
coefficients given by the Bessel coordinates at the class representatives of the central
translate of `φ` by `D.latticeScale 0`. -/
theorem poincare_eq_poincareMap_comp :
    D.poincare = D.filling_fits.poincareMap ∘ₗ (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap := by
  have hj_genericConst : WeilData.j * (D.gradingY 0).genericConst =
      -(D.filling.M * D.filling.deltaE : D.E)⁻¹ := by
    have hj_ne_zero : (WeilData.j : D.E) ≠ 0 := WeilData.j_ne_zero
    simp [gradingY, filling, M, field]
  exact D.filling_fits.rieszMap_besselPeriodOn_eq_poincareMap_comp
    (h_dim := inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0))))
    (D.latticeScale 0) (fun v ↦ (D.besselSystemWithAverage v).2) hj_genericConst

end New.Data

end
