module

public import Lib.CM.FormalGroup.PrimeNotation
public import New.Setting.AdmissibleDataCore
public import New.NumberTheory.Fields.DataExistence.ReductionDataExistence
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

end New.Data

end
