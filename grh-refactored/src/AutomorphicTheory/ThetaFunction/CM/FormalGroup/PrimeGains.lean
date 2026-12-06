module

public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation

/-!
# Prime gains and collisions of long rows

## Relation to the literature

Source: undetermined.
-/

@[expose] public section


namespace ThetaFunction

open scoped Classical in
/-- The sum of positive weight differences against the partner places, scaled by the
valuation of the prime generator. -/
noncomputable def localPrimeSum {Φ : Type*} [Mul Φ]
    (d p : ℕ) [Fact d.Prime] (partner : ℕ → Φ) (weight : Φ → ℕ)
    (y : ℝ) (τ : Φ) : ℝ :=
  piPrimeValuation d p * ∑' e : ℕ,
    if e ∈ positivePartnerExponents d p
    then (y / p ^ e - weight (partner e * τ))⁺ else 0

/-- The sum of the local contributions at the weights of all the places. -/
noncomputable def localPrimeSumTotal {Φ : Type*} [Fintype Φ] [Mul Φ]
    (d p : ℕ) [Fact d.Prime] (partner : ℕ → Φ) (weight : Φ → ℕ) : ℝ :=
  ∑ τ : Φ, localPrimeSum d p partner weight (weight τ) τ

/-- The prime gain along `m` lifts, with the contributions from long rows of weight `a`
and from the source of rank `k`. -/
noncomputable def gainAtPrime {Φ : Type*} [Fintype Φ] [Mul Φ]
    (d p m k : ℕ) [Fact d.Prime] (a : ℝ) (aPlaces : Finset Φ)
    (partner : ℕ → Φ) (weight : Φ → ℕ) : ℝ :=
  m * ((∑ τ ∈ aPlaces, localPrimeSum d p partner weight a τ) +
    k * localPrimeSumTotal d p partner weight)

/-- A collision at exponent `e` means that both the place and its partner retain a long row. -/
def IsCollision {Φ : Type*} [Mul Φ] [DecidableEq Φ]
    (d p : ℕ) [Fact d.Prime] (aPlaces ev : Finset Φ) (partner : ℕ → Φ)
    (τ : Φ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents d p ∧ τ ∈ aPlaces \ ev ∧
    partner e * τ ∈ aPlaces \ ev

open scoped Classical in
/-- The total of `a / p^e` over the collisions at a prime. -/
noncomputable def collisionSum {Φ : Type*} [Fintype Φ] [Mul Φ] [DecidableEq Φ]
    (d p : ℕ) [Fact d.Prime] (a : ℝ) (aPlaces ev : Finset Φ)
    (partner : ℕ → Φ) : ℝ :=
  ∑ τ : Φ, ∑' e : ℕ, if IsCollision d p aPlaces ev partner τ e then a / p ^ e else 0

/-- Each local collision contributes a nonnegative term to the collision sum. -/
lemma collisionSum_nonneg
    {Φ : Type*} [Fintype Φ] [Mul Φ] [DecidableEq Φ]
    (d p : ℕ) [Fact d.Prime] (a : ℝ) (aPlaces ev : Finset Φ) (partner : ℕ → Φ)
    (ha : 0 ≤ a) : 0 ≤ collisionSum d p a aPlaces ev partner := by
  unfold collisionSum
  exact Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by split <;> positivity

end ThetaFunction
