module

public import AutomorphicTheory.ThetaLift.DescentPair.CharacterPairLift
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.TwistRatioBounds
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Good twist criteria

Denominator and inverse-ratio bounds control the twists used in the determinant comparison.
-/

open ClassField NumberFields PadicHodge ProductFormula ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

namespace ThetaLift.Selmer

/-- The projection to `Z` is cleared by an operator with controlled determinant.
On test forms the projection to each specified lift line has bounded pairing.
Its specialization to the standard lift is
`AdmissibleData.HasRegularProjectionAndPairingBoundsAt`. -/
structure HasProjectionAndPairingBounds
    {E r n Pair : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {pairRank : Pair → Type} [∀ a, Fintype (pairRank a)] [∀ a, DecidableEq (pairRank a)]
    {p : ℕ} [Fact p.Prime] (embedding : ℂ ≃+* PadicAlgCl p)
    (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (Z : Submodule ℂ O.FormV) (pairData : ∀ a, LValueData E (pairRank a))
    (liftVector : ∀ a, (pairData a).descentPair.FormV)
    (projectionBound mainPairBound : ℝ) : Prop where
  /-- An operator of controlled determinant clears the denominator of the projection. -/
  clearsProjection : ∃ Λ : Module.End ℂ Z,
    ClearsProjectionAt embedding O e₀ Z projectionBound Λ
  /-- The pairings of the projections of test forms to the chosen lift line are bounded. -/
  mainPair (a : Pair) {Ξ Ξ' : (pairData a).descentPair.FormV}
    (hΞ : (pairData a).descentPair.IsTestForm p Ξ)
    (hΞ' : (pairData a).descentPair.IsTestForm p Ξ') :
    ‖embedding (inner ℂ ((ℂ ∙ liftVector a).starProjection Ξ)
      ((ℂ ∙ liftVector a).starProjection Ξ'))‖ ≤ Real.exp mainPairBound

end ThetaLift.Selmer
