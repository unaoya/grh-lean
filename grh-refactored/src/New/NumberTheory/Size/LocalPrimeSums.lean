module

public import Lib.CM.FormalGroup.PrimeNotation
public import New.Setting.AdmissibleData
public import New.NumberTheory.Fields.DataExistence.LevelRange
public import New.NumberTheory.PrimeSums
public import New.Setting.CMConstants.VacuumCMConstants
public import Lib.CM.FiniteLattices
public import Lib.Weil.ThetaFunctionals.CanonicalTheta
public import New.NumberTheory.Zeros.PrimeError

/-!
# Local summands for prime sums

The local weights collect the positive partner exponents for each prime.
-/

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P) (p : ℕ)

/-- The prime sum s_p(y, σ) = v(π_p) ∑_{e ∈ I_p} (y/p^e − w(u(−p^e) σ))⁺. Here v(π_p) is
`New.piPrimeValuation` (1/2 if p = d, and 1 otherwise), I_p is `New.positivePartnerExponents` (the
odd numbers if p is inert, all e ≥ 1 if p = d, none if p splits), and w is `New.Data.weight` (b on
the set `New.Data.bPlaces`, a/x₁ elsewhere). The infinite places form the group (ℤ/q₁)^×, with
q₁ = `New.Data.q₁`; u(ν) = `New.Data.placeOfInt` ν is the place given by the class of ν if ν is
prime to q₁, and the identity place otherwise. -/
def localPrimeSum (y : ℝ) (σ : D.Φ) : ℝ := piPrimeValuation P.d p *
  ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then
    (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0

/-- The total F(p) = ∑_σ s_p(w(σ), σ) of the prime sums s_p = `New.Data.localPrimeSum` p over the
infinite places σ, with w = `New.Data.weight`. -/
def localPrimeSumTotal : ℝ := ∑ σ : D.Φ, D.localPrimeSum p (D.weight σ) σ

section

open Real Nat

/-- The series of `(y / p ^ e - κ(-p ^ e σ))⁺` over `e ∈ I_p = positivePartnerExponents P.d p` (the
odd numbers if `p` is inert, all `e ≥ 1` if `p = d`, none if `p` splits) converges; `κ = D.weight`
is the weight of a place. -/
lemma summable_posPart_sub_weight (D : Data P) (p : ℕ) [Fact p.Prime] (y : ℝ) (σ : D.Φ) :
    Summable fun e : ℕ ↦ if e ∈ positivePartnerExponents P.d p then
      (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0 := by
  -- Compare with the series of the norms of `y / p ^ e` over the same `e`.
  refine (hasSum_div_pow_positivePartnerExponents P.d p y).summable.norm.of_norm_bounded
    fun e ↦ ?_
  -- The bound at each `e` is `(y / p ^ e - κ)⁺ ≤ |y / p ^ e|`, as `κ ≥ 0`.
  split_ifs
  · rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def]
    exact sup_le ((sub_le_self _ (cast_nonneg _)).trans (le_norm_self _)) (norm_nonneg _)
  · simp

end

end New.Data

end
