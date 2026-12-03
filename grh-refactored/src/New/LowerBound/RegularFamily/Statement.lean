module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.Setting.Sizes.RegularFamilyBudget
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import New.ThetaLift.SingleLifts.TwistGoodLifts
public import New.NumberTheory.Twists.LValues.CriticalPairRatio
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Good twist criteria

Denominator and inverse-ratio bounds control the twists used in the determinant comparison.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

namespace New.Data

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at an embedding `ι : ℂ ≃ ℚ̄_p` are written as norms:
`v_ι(y) ≥ -β_p` reads `‖ι y‖ ≤ exp (β_p log p)`.
-/

section FitTwists

open Set Selmer

variable {P : Parameters} (D : Data P)

open scoped Classical in
/-- Let `Z` be the space of lifts from `W_j` for the twist `ϑ`, the range of `D.goodLift ϑ j` in the
forms on the space `V` of the lift datum `D.descentPair ϑ j`, and let `pr` be the orthogonal
projection to `Z`. Some operator `Λ` on `Z` has `log |ι (det Λ)| ≥ -(dim Z) r β` for `r = D.r`,
and makes `Λ (pr y)` integral at `ι` for every form `y` integral at `ι` and orthogonal to the
false lifts. A form is integral (`IntegralForm`) if all its values lie in the unit ball of the
`p`-adic gauge at `ι`. The false lifts (`IsOrthogonalToFalseLifts`) are the forms orthogonal to `Z`,
in the image of the idempotent `D.e₀`, that are killed by the Hecke polynomial at its test value at
some split place off the level. -/
def ClearsProjection {p : ℕ} [Fact p.Prime] (embedding : ℂ ≃+* PadicAlgCl p) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ (D.goodLift ϑ j).range,
    Selmer.ClearsProjectionAt embedding (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range β Λ

/-- At the given embedding, the determinant which clears the projection to all lifts has the
logarithmic allowance `projectionBound`. The main-pair projection pairings have
logarithmic bound `mainPairBound`.
The former name `HasDenominatorsLe` referred to the common role of these two bounds in clearing
lift denominators. -/
structure HasProjectionAndPairingBounds {p : ℕ} [Fact p.Prime] (embedding : ℂ ≃+* PadicAlgCl p) (ϑ : D.Twist) (j : ℕ)
    (projectionBound mainPairBound : ℝ) : Prop where
  /-- An operator of controlled determinant clears the denominator of the projection. -/
  clearsProjection : D.ClearsProjection embedding ϑ j projectionBound
  /-- For a main pair for `j` and two test forms (`IsTestForm`: integral above `p` and orthogonal to
  the false lifts in the kernel of the adjoint of the lift), the inner product of the projections to
  the line of the lift of the constant function, with the vacuum and derivative scales, has norm at most
  `exp mainPairBound` at the given embedding. -/
  mainPair (pair : D.CriticalPair) (hp : pair.IsMainPair j)
    {Ξ Ξ' : (pair.lValueData hp.hasLiftRank ϑ).descentPair.FormV}
    (hΞ : (pair.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm p Ξ)
    (hΞ' : (pair.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm p Ξ') :
    ‖embedding (inner ℂ ((ℂ ∙ CriticalPair.normalizedPairLift hp.hasLiftRank ϑ).starProjection Ξ)
      ((ℂ ∙ CriticalPair.normalizedPairLift hp.hasLiftRank ϑ).starProjection Ξ'))‖ ≤ Real.exp mainPairBound

/-- At each prime and embedding, the twist has prime-to-`p` modulus and its ramified inverse
ratios have the indicated logarithmic norm bound.
The former name `HasSmallRatios` referred to the small norms of inverse ratios used to choose
twists. -/
structure HasCoprimeModuliAndInverseRatioBounds (θ : PrimePadicIso → D.MFoldTwist) (ratioBound : ℕ → ℝ) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime of `ι`. -/
  coprime (ι : PrimePadicIso) : Nat.Coprime ι.1 (θ ι).normQ
  /-- The bound at `ι` for the inverse ratio of the `j`-th power, with either sign. -/
  norm_inv_ratio_le (ι : PrimePadicIso) (j : D.LiftIndex) (pair : D.CriticalPair)
    (s : ℤˣ) (hp : pair.IsRamified) :
    ‖ι.iso (pair.ratio ((θ ι).powTwist j) s)⁻¹‖ ≤ Real.exp (ratioBound ι.prime)

/-- A family satisfying the three local bounds: one for the inverse ratio, one for the
projection to all lifts, and one for the pairings at the main pairs.
The former name `IsRegularFamily` referred to a family of twists with the local estimates
required for the height bounds. -/
structure HasPrimewiseTwistBounds (θ : PrimePadicIso → D.MFoldTwist)
    (ratioBound projectionBound mainPairBound : ℕ → ℝ) : Prop
    extends D.HasCoprimeModuliAndInverseRatioBounds θ ratioBound where
  /-- The two denominator estimates at the specified embedding and power. -/
  hasDenominatorsLe (j : D.LiftIndex) (ι : PrimePadicIso) :
    D.HasProjectionAndPairingBounds ι.2 ((θ ι).powTwist j) j
      (projectionBound ι.prime) (mainPairBound ι.prime)

end FitTwists

end New.Data
