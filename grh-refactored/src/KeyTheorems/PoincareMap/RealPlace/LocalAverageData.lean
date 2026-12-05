module

public import KeyTheorems.PoincareMap.RealPlace.BesselSystemType

/-!
# The data of a local Bessel average
-/

open MatrixAlgebra

@[expose] public section

namespace PoincareMap

open MeasureTheory

/-- The point, normalization and value vector realizing a local Bessel system as a Bessel
average for the given Harish-Chandra parameter. -/
structure BesselAverageData {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} {b : ℝ} {f : ℕ}
    [DiscreteSeries.UnitarySignFrame 𝔰 ε] (B : BesselSystem 𝔰 b f)
    (l : _root_.DiscreteSeries.HCParam ε) where
  /-- The point where the average is formed. -/
  point : 𝔰.G₁
  /-- The scalar that normalizes the average. -/
  normalization : ℝ
  /-- The value vector of the average. -/
  vector : EuclideanSpace ℂ B.Index
  /-- The integrand is integrable and the normalized average gives the full Bessel function. -/
  spec (y : 𝔰.G₁) :
    Integrable (DiscreteSeries.besselIntegrand l B.rep point vector y) 𝔰.besselGraphMeasure ∧
      B.besselFn .full y = normalization • DiscreteSeries.besselAverage l B.rep point vector y

end PoincareMap
