module

public import AutomorphicTheory.ThetaLift.Kernels.RowCosts

/-!
# Conjugate growth exponent for a jet map

The exponent adds the vacuum bound, the variable-count term and the two
row costs for a single translate.
-/

open MatrixAlgebra

@[expose] public section

noncomputable section

namespace ThetaLift

open Finset Real

/-- The norm exponent for one translate, from the vacuum bound, the number of jet
variables, and the Schur growth exponent of the rows. -/
def jetMapConjugateExponentAt {Φ : Type} [Fintype Φ]
    (vacuum : ℝ) (sourceRank targetRank a : ℕ) (ranks : Φ → ℕ) (columns : Φ → ℕ → ℕ)
    (jetSize : ℕ → ℝ) : ℝ :=
  vacuum +
    Fintype.card Φ * (targetRank * sourceRank) * log (2 * ((a : ℝ) + 1) + 2) +
    ((∑ τ : Φ, ∑ i ∈ range sourceRank, (diagramWeight ranks columns (τ, i) : ℝ) / (a + 1)) +
      rowSizeSumAt sourceRank targetRank columns jetSize) / 2

end ThetaLift

end
