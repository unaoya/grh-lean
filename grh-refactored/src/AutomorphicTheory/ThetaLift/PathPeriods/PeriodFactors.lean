module

public import AutomorphicTheory.ThetaLift.Chains.LiftNormalizationFactors
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import AutomorphicTheory.ThetaLift.Grid.Paths
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic

/-!
# Factors for the first-path integral, the last-path period, and the lower-chain pairing

The level comparison and the restriction coefficient determine the factor in the first-path
integral. The lower-chain pairing also uses the terminal Weyl dimension and the scalar of the
reference twist. Along the last path, the lift coefficients use edge vacuum normalizations
and the endpoint levels. The path period denominator combines the pairing denominator with the
product of the denominators for the lifts.

## Relation to the literature
Source: known.
-/

open Fintype Finset Matrix NumberFields SchurModule

@[expose] public section


open Exchange

namespace ThetaLift


/-- The pairing denominator together with the denominators of the lifts on every edge of
the two halves of a grid path. -/
def gridPathPeriodDenominator {m : ℕ} (Γ : TwoGridPath m) (pairingDenominator : ℕ)
    (edgeDenominator : GridNode × GridNode → ℕ) : ℕ :=
  pairingDenominator * ∏ e ∈ Γ.edges, edgeDenominator e

/-- A common lift denominator along the last path contributes one power for each of the two
rows, each of length `m`. -/
lemma gridPathPeriodDenominator_last_const (m pairingDenominator edgeDenominator : ℕ) :
    gridPathPeriodDenominator (TwoGridPath.last m) pairingDenominator (fun _ ↦ edgeDenominator) =
      pairingDenominator * (edgeDenominator ^ m * edgeDenominator ^ m) := by
  rw [gridPathPeriodDenominator, TwoGridPath.prod_edges_last, Fintype.prod_bool]
  simp only [Finset.prod_const, card_range]

end ThetaLift
