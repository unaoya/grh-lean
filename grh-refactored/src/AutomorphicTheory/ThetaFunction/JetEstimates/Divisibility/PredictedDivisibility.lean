module

public import AutomorphicTheory.ThetaFunction.YoungDiagram.General.DiagramWeightBounds
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation
public import New.YoungDiagram.Sizes.TruncatedDiagramCounts

/-! # Predicted divisibility for a truncated diagram -/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Finset

/-- The pair of heights `h` at the place `σ` and `h'` at the place `σ'` is exempt for the set `ev`
of marked places: `h = 1`, and either `σ` is marked or `h' = 1` and `σ'` is marked. -/
def ThetaFunction.IsExemptPair {Φ : Type*} (ev : Finset Φ) (σ σ' : Φ) (h h' : ℕ) : Prop :=
  h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)

namespace ThetaFunction

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (d p : ℕ) (pr : ℕ → Φ → Φ) (κ : Φ → ℕ → ℕ) (N : ℕ)

/-- The sum of the deduction terms for the couplings of the places `τ` with their partners `pr e τ`,
without marked places; it is zero unless `e` lies in `I_p° = partnerExponents d p`. -/
noncomputable def deductionAt [Fact d.Prime] (e : ℕ) : ℝ :=
  if e ∈ partnerExponents d p then ∑ τ : Φ, columnBoxOverlapBound p κ N ∅ τ (pr e τ) e else 0

/-- Each box of a column of height below `N` gains `gammaPrime d p`. The loss is
`piPrimeValuation d p` times the sum of the column and box overlaps with partner places.
For `p = d` the partner at exponent zero contributes to the deduction. -/
noncomputable def predictedDivisibility [Fact d.Prime] : ℝ :=
  gammaPrime d p * boxes κ N -
    piPrimeValuation d p * ∑' e : ℕ, @deductionAt Φ _ ((fun x y : Φ ↦ Classical.propDecidable (x = y))) d p pr κ N _ e

end ThetaFunction
