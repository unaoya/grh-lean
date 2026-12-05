module

public import KeyTheorems.PoincareMap.RealPlace.LocalAverageData
public import KeyTheorems.PoincareMap.Series.PeriodExpansion

/-!
# The point and functional of the Bessel period
-/

open DiscreteSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

namespace PoincareMap.BesselSeriesData.MatchesGradedSpace

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : BesselSeriesData E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}
  [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-- Pull the local points for the Bessel averages back to the real points of the fitting
Hermitian space. -/
noncomputable def besselPoint (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange)
    (localPoint : NumberField.InfinitePlace E → 𝔰.G₁) : GInf E ε :=
  X.realHomeomorph.symm localPoint

/-- The Bessel-period point and functional determined by the local averages of the filling
series. -/
noncomputable def besselPeriodInputs [WeilData E]
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange)
    (A : (v : NumberField.InfinitePlace E) → BesselAverageData (S.besselSystem v) (l v)) :
    GInf E ε × ((WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ) :=
  (X.besselPoint (fun v ↦ (A v).point),
    X.besselPeriodFunctional (fun v ↦ (A v).normalization) (fun v ↦ (A v).vector))

end PoincareMap.BesselSeriesData.MatchesGradedSpace
