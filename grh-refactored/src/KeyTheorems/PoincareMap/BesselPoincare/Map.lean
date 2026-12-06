module

public import KeyTheorems.PoincareMap.Map
public import KeyTheorems.PoincareMap.Series.BesselPeriodInputs

/-! # Poincaré series at the chosen Bessel average -/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields PoincareMap SchurModule Weil

@[expose] public section

noncomputable section

namespace PoincareMap.BesselSeriesData.MatchesGradedSpace

open MeasureTheory Matrix UnitaryGroups

/-- The Riesz map of the period at the point and functional supplied by
the local Bessel averages. -/
def rieszMapOfBesselAverages
    {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [S.HasLevelAndSizeBounds]
    {ε : 𝔰.BesselIndex → ℤˣ} [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε]
    {l : NumberField.InfinitePlace E → HCParam ε}
    {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
    {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)}
    {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}
    [h_dim : FiniteDimensional ℂ (levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel)]
    {η : Gf E 𝔰.κ} (h : S.MatchesGradedSpace V l kw Y η fitScale fitChange)
    (A : (v : NumberField.InfinitePlace E) → BesselAverageData (S.besselSystem v) (l v)) :
    levelSpace (algFormRep kw 0) S.sourceLevel →ₗ[ℂ]
      levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel :=
  let period := h.besselPeriodInputs A
  rieszMap (Y.besselPeriodOn (odd_two_mul_add_one _)
    (levelSpace (algFormRep kw 0) S.sourceLevel)
    (levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel) period.1 period.2)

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
    h.rieszMapOfBesselAverages A =
      h.poincareMap ∘ₗ (h.translatedSourceFormCoords z).toLinearMap := by
  let period := h.besselPeriodInputs A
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

end
