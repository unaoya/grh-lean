module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import MainProof.Data.PrimeLossBounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.ClassField.NumberTheory.Zeros.PrimeError

/-!
# Standard prime sums and their remainder

## Relation to the literature

Source: undetermined.
-/

open ClassField CyclotomicTower Finset Real ThetaFunction

@[expose] public section

open ThetaFunction

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Stirling

variable {P : Parameters} (D : AdmissibleData P)

/-- The expected value `s_main = a (log (a / κ̄) + c₁)` of the mean of the prime sums `s_fin(a, τ)`
over the `a`-places `τ`, that is, the main term of this mean (see `sum_aPlaces_primeSum` and
`card_aPlaces_mul_mainPrimeSum`). Here `log κ̄` is the mean of `log κ(τ)` over all `f` places, `κ`
is the weight, and `c₁ = (logDerivMean P.d 1 1).re`. -/
def mainPrimeSum : ℝ :=
  ThetaFunction.mainPrimeSum P.d D.a D.f D.weight

/-- The standard period ratio satisfies `log (M / Ω) ∈ [20 logB, 23 logB]`. -/
lemma log_M_div_bigOmega_mem_Icc {P : Parameters} (D : AdmissibleData P) :
    log ((D.M : ℝ) / P.bigOmega D.towerExp) ∈ Set.Icc (20 * D.logB) (23 * D.logB) := by
  have h_omega : |P.bigOmega D.towerExp| ≤ 1 := by
    simpa using (D.hasLogUpper_iff.1
      (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))
  have h_lower : exp (20 * D.logB) ≤ (D.M : ℝ) := by
    simpa only [AdmissibleData.b, ← exp_nat_mul, Nat.cast_ofNat] using D.M_mem_Icc.1
  have h_upper : (D.M : ℝ) / P.bigOmega D.towerExp ≤ exp (23 * D.logB) := by
    simpa only [← exp_nat_mul, Nat.cast_ofNat] using
      (D.le_of_hasLogBound : (D.M : ℝ) / P.bigOmega D.towerExp ≤ exp D.logB ^ 23)
  exact Real.log_M_div_bigOmega_mem_Icc Parameters.bigOmega_pos
    (le_of_abs_le h_omega) h_lower h_upper

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, that is, `m k` times the direction
amount. Here `m = D.m` is the number of theta lifts in each chain; the source has rank
`k = D.k = r + 1 - m` and the target has rank `r = D.r`. -/
def mainAmount : ℝ :=
  ClassField.mainAmount D.m D.k (ClassField.directionAmount P.d D.a D.placeOfInt D.weight D.jetSize)

/-- The total remainder `rem = ∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`; `s_fin` is
`weightedPrimeSum` and `s_main` is `D.mainPrimeSum`. -/
def totalRemainder : ℝ :=
  ThetaFunction.totalRemainder P.d D.a D.placeOfInt D.weight D.aPlaces D.mainPrimeSum

/-- The number `f` of all places is the number of `a`-places times `φ(q₀)`. -/
lemma f_eq_card_aPlaces_mul : D.f = #D.aPlaces * P.q₀.totient := by
  have h_card : #D.aPlaces = towerDeg D.towerExp :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P := P) (P.q₀.dvd_mul_right (towerDeg D.towerExp))
  rw [h_card]
  exact numInfPlaces_E D.towerExp

/-- The main amount satisfies `0 ≤ D.mainAmount` because the logarithm of
the period ratio is at least `4 * log D.x₁`. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := by
  have h_cutoff : 4 * log D.x₁ ≤ D.logB := by
    simpa only [AdmissibleData.x₁, log_exp] using (D.le_of_hasLogBound : 4 * D.logX₁ ≤ D.logB)
  have h_logB : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h_ratio : 4 * log D.x₁ ≤ log ((D.M : ℝ) / P.bigOmega D.towerExp) := calc
    _ ≤ D.logB := h_cutoff
    _ ≤ 20 * D.logB := by linarith
    _ ≤ _ := D.log_M_div_bigOmega_mem_Icc.1
  unfold mainAmount ClassField.mainAmount ClassField.directionAmount
  refine mul_nonneg (by positivity) (sum_nonneg fun τ _ ↦ ?_)
  have h_place := (ThetaFunction.jetRowSize_sub_weightedPrimeSum_mem_Icc P.d D.placeOfInt D.weight
    (a := D.a) (q := (D.M : ℝ) / P.bigOmega D.towerExp) (x₁ := D.x₁) τ
    D.le_of_hasLogBound (fun σ ↦ (D.weight_mem_Icc σ).1)
    (by exact_mod_cast (D.le_of_hasLogBound : (D.weight τ : ℝ) ≤ D.a))).1
  exact (mul_nonneg (Nat.cast_nonneg (D.weight τ)) (sub_nonneg.2 h_ratio)).trans h_place

end AdmissibleData

end
