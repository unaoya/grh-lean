module

public import New.ThetaLift.Descent.FalseLifts
public import New.ThetaLift.GoodLifts.TwistGoodLifts
public import New.NumberTheory.LValues.TwistRatio.CriticalPairRatio
public import New.ThetaLift.HeckeValues.CharacterLiftNorm
public import New.Lattice.Heights

/-!
# Good twist criteria

Denominator and height bounds control the twists used in the determinant comparison.
-/

@[expose] public section

namespace New.Data

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

section FitTwists

open Set Selmer

variable {P : Parameters} (D : Data P)

/-- The bound `denominatorBudget = f a log³ b / (m k)` for the sum over all primes of the
logarithmic denominator bounds. The numerator is `D.errorUnit`, with `f` the number of infinite
places of `E`, `b` the weight scale of the data and `a = x b` for `x` the length of the prime sum;
`m` is the number of lifts and `k = r + 1 - m`. -/
noncomputable abbrev denominatorBudget : ℝ := D.errorUnit / (D.m * D.k)

open scoped Classical in
/-- Let `Z` be the space of lifts from `W_j` for the twist `ϑ`, the range of `D.goodLift ϑ j` in the
forms on the space `V` of the lift datum `D.descentPair ϑ j`, and let `pr` be the orthogonal
projection to `Z`. Some operator `Λ` on `Z`, with `log |ι (det Λ)| ≥ -(dim Z) r β` for `r = D.r`,
makes `Λ (pr y)` integral at `ι` for every form `y` that is integral at `ι` and orthogonal to the
false lifts. A form is integral (`IntegralForm`) if all its values lie in the unit ball of the
`ℓ`-adic gauge at `ι`. The false lifts (`IsOrthogonalToFalseLifts`) are the forms orthogonal to `Z`,
in the image of the idempotent `D.e₀`, that are killed by the Hecke polynomial at its test value at
some split place off the level. -/
def ClearsProjection {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ (D.goodLift ϑ j).range,
    Real.exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (D.r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ LevelPlaces.LevelForm.IntegralForm ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩,
      (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ y →
        (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto y) : (D.descentPair ϑ j).FormV) ∈
          LevelPlaces.LevelForm.IntegralForm ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩

/-- At `ι`, the determinant which clears the projection to all lifts has the
logarithmic allowance `projectionBound`. The main-pair projection pairings have
logarithmic bound `mainPairBound`. -/
structure HasDenominatorsLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (projectionBound mainPairBound : ℝ) : Prop where
  /-- An operator of controlled determinant clears the denominator of the projection. -/
  clearsProjection : D.ClearsProjection ι ϑ j projectionBound
  /-- For a main pair for `j` and two test forms (`IsTestForm`: integral above `ℓ` and orthogonal to
  the false lifts in the kernel of the adjoint of the lift), the inner product of the projections to
  the line of the lift of the constant function has norm at most `exp β` at `ι`. -/
  mainPair (p : D.CriticalPair) (hp : p.IsMainPair j)
    {Ξ Ξ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.FormV}
    (hΞ : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ)
    (hΞ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).pairLift).starProjection Ξ)
      ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).pairLift).starProjection Ξ'))‖ ≤ Real.exp mainPairBound

/-- At each prime and embedding, the twist has prime-to-`ℓ` modulus and its ramified inverse
ratios have the indicated logarithmic norm bound. -/
structure HasSmallRatios (θ : PrimePadicIso → D.MFoldTwist) (ratioBound : ℕ → ℝ) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime of `ι`. -/
  coprime (ι : PrimePadicIso) : Nat.Coprime ι.1 (θ ι).normQ
  /-- The bound at `ι` for the inverse ratio of the `j`-th power, with either sign. -/
  norm_inv_ratio_le (ι : PrimePadicIso) (j : D.LiftIndex) (p : D.CriticalPair)
    (s : ℤˣ) (hp : p.IsRamified) :
    ‖ι.iso (p.ratio ((θ ι).powTwist j) s)⁻¹‖ ≤ Real.exp (ratioBound ι.prime)

/-- A family satisfying the three local bounds: one for the inverse ratio, one for the
projection to all lifts, and one for the pairings at the main pairs. -/
structure IsRegularFamily (θ : PrimePadicIso → D.MFoldTwist)
    (ratioBound projectionBound mainPairBound : ℕ → ℝ) : Prop
    extends D.HasSmallRatios θ ratioBound where
  /-- The two denominator estimates at the specified embedding and power. -/
  hasDenominatorsLe (j : D.LiftIndex) (ι : PrimePadicIso) :
    D.HasDenominatorsLe ι.2 ((θ ι).powTwist j) j
      (projectionBound ι.prime) (mainPairBound ι.prime)

end FitTwists

end New.Data
