module

public import New.GoodTwists.FirstOrder.ClearingBound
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

/-- At `ι` and for the twist `ϑ`, two bounds hold. An operator on the space `Z` of lifts from `W_j`,
with determinant of norm at least `exp (-(dim Z) r β)` at `ι`, clears the denominators of the
projection to `Z` (`ClearsProjection`). For each main pair `p = (ν, z)` for `j`, the inner product
of the projections of two test forms (`IsTestForm`) to the line of the lift of `ν ϑ` has norm at
most `exp β`. Here `p.lValueData _ ϑ` is the datum of the theta lift of the character `ν ϑ` from
`U(1)` to the definite space of rank `2 z`, its `descentPair.FormV` is the space of forms on that
space, and its `pairLift` is the lifted form. -/
structure HasDenominatorsLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop where
  /-- An operator of controlled determinant clears the denominator of the projection. -/
  clearsProjection : D.ClearsProjection ι ϑ j β
  /-- For a main pair for `j` and two test forms (`IsTestForm`: integral above `ℓ` and orthogonal to
  the false lifts in the kernel of the adjoint of the lift), the inner product of the projections to
  the line of the lift of the constant function has norm at most `exp β` at `ι`. -/
  mainPair (p : D.CriticalPair) (hp : p.IsMainPair j)
    {Ξ Ξ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.FormV}
    (hΞ : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ)
    (hΞ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).pairLift).starProjection Ξ)
      ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).pairLift).starProjection Ξ'))‖ ≤ Real.exp β

/-- The reals `γ ℓ`, one for each prime `ℓ`, bound the logarithms of the denominators
(`HasDenominatorsLe`) for the `j`-th powers of the twists `θ ι`, and their sum stays within the
budget `denominatorBudget`. -/
structure IsDenominatorBound (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex) (γ : ℕ → ℝ) :
    Prop where
  /-- The sum of `γ ℓ` over a finite set of primes is at most `denominatorBudget`. -/
  sum_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : ∑ ℓ ∈ T, γ ℓ ≤ D.denominatorBudget
  /-- At `ι`, with prime `ℓ = ι.1`, both bounds of `HasDenominatorsLe` hold for the `j`-th power of
  `θ ι` with `β = γ ℓ`. -/
  hasDenominatorsLe (ι : PrimePadicIso) : D.HasDenominatorsLe ι.2 ((θ ι).powTwist j) j (γ ι.1)

/-- A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, has small ratios
if the modulus of `θ ι` is prime to `ℓ` and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j`
and their inverses have, for every ramified pair, inverse ratios of L-values of height at most
`D.x₁`, the second cut-off of the data. -/
structure HasSmallRatios (θ : PrimePadicIso → D.MFoldTwist) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime `ℓ = ι.1` of `ι`. -/
  coprime (ι : PrimePadicIso) : Nat.Coprime ι.1 (θ ι).normQ
  /-- For a ramified pair, the inverse ratios of L-values at the `j`-th powers of the twists
  (`s = 1`) or at their inverses (`s = -1`) form a family of height at most `D.x₁`. -/
  height_le (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    HeightLe (D.x₁) fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j) s)⁻¹

/-- The bound at a prime is `(β_ℓ + v_ℓ(h₁)) log ℓ`, where `β_ℓ` is the clearing
allowance and `h₁` is the rank-one class number. -/
noncomputable def regularDenominatorBound (ℓ : ℕ) : ℝ :=
  ((Selmer.clearingBound D ℓ : ℝ) +
    padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel))) * Real.log ℓ

/-- The logarithmic bound splits as `β_ℓ log ℓ + v_ℓ(h₁) log ℓ` for the clearing and
rank-one class-number terms. -/
lemma regularDenominatorBound_eq_add (ℓ : ℕ) :
    D.regularDenominatorBound ℓ =
      Selmer.clearingBound D ℓ * Real.log ℓ +
        padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * Real.log ℓ :=
  add_mul _ _ _

/-- A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it
has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j`
have denominators within the budget `denominatorBudget` (`IsDenominatorBound`). -/
structure IsRegularFamily (θ : PrimePadicIso → D.MFoldTwist) : Prop extends D.HasSmallRatios θ where
  /-- Over each finite set of primes `T`, `∑ ℓ ∈ T, D.regularDenominatorBound ℓ ≤ D.denominatorBudget`. -/
  sum_regularDenominatorBound_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∑ ℓ ∈ T, D.regularDenominatorBound ℓ ≤ D.denominatorBudget
  /-- At `ι` the denominators of `(θ ι).powTwist j` satisfy `HasDenominatorsLe`
  with the logarithmic bound `D.regularDenominatorBound ι.1`. -/
  hasDenominatorsLe (j : D.LiftIndex) (ι : PrimePadicIso) :
    D.HasDenominatorsLe ι.2 ((θ ι).powTwist j) j (D.regularDenominatorBound ι.1)

variable {D} in
/-- The local bounds for the `j`-th powers satisfy `D.IsDenominatorBound θ j D.regularDenominatorBound`. -/
lemma IsRegularFamily.denominatorBound_spec {θ : PrimePadicIso → D.MFoldTwist}
    (self : D.IsRegularFamily θ) (j : D.LiftIndex) :
    D.IsDenominatorBound θ j D.regularDenominatorBound :=
  ⟨self.sum_regularDenominatorBound_le, self.hasDenominatorsLe j⟩

end FitTwists

end New.Data
