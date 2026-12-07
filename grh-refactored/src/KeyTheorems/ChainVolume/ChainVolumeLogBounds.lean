module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import KeyTheorems.ChainVolume.ChainVolumeBounds
public import KeyTheorems.GoodTwists.RegularFamily.ProjectionLogBounds

/-!
# Archimedean and finite logarithmic bounds for the chain volume reciprocal

The archimedean term separates the jet sum from the comparison and base Hecke allowances.
The finite sum separates the weighted prime sums from the local allowances.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil

@[expose] public section


open ThetaLift.Exchange

open ThetaLift.Rows

open Rows

namespace ThetaLift

open Finset

/-- The archimedean chain reciprocal separates the negative jet-size sum
from the comparison and base Hecke allowances. -/
lemma chainReciprocalArchLogBound_mul_sub_eq
    (dim degree lifts : ℕ) (comparison baseHecke jet : ℝ) :
    chainReciprocalArchLogBound lifts dim comparison (degree * (baseHecke - jet)) =
      -(dim : ℝ) * (lifts * degree * jet) +
        dim * (lifts * (comparison + degree * baseHecke)) := by
  unfold chainReciprocalArchLogBound
  ring

open GoodTwists.Selmer NumberField GaloisRep _root_.Selmer UnitaryGroups Real in
/-- The weighted prime sums in the finite chain reciprocal are bounded separately
from the projection, pairing and inverse-ratio allowances. -/
lemma sum_chainReciprocalLocalLogBound_le_of_level_and_weights
    {P : Parameters} {stage : ℕ} {d : ℕ} [NeZero d]
    [Algebra (P.E stage) Ω]
    (hd : (d : NumberField.RingOfIntegers (P.E stage)) ∈ differentIdeal ℤ (NumberField.RingOfIntegers (P.E stage)))
    {K : Subgroup (Gf (P.E stage) Unit)} (G classRank : ℕ) [NeZero G]
    (h_rank : 1 ≤ classRank) (h_K : principalLevel Unit (G : NumberField.RingOfIntegers (P.E stage)) ≤ K)
    {x : ℝ} (h_x : 0 ≤ x)
    (h_basis : let f := Core.numInfPlaces (P.E stage)
      let c : ℕ := 1 + 2 * (6 * d * (f * classRank) ^ 2) ^ 3
      (4 * f * classRank ^ 2 : ℕ) * log c ≤ x ^ 29)
    (h_index : (2 * Core.numInfPlaces (P.E stage) * classRank ^ 2 : ℕ) ≤ x ^ 29)
    (h_scale : x ^ 29 * (1 + log G) ≤ x ^ 30)
    (h_class : let f := Core.numInfPlaces (P.E stage)
      log ((2 ^ (2 * f) * (rootDiscr (P.E stage) ^ f) ^ 2) ^ (2 * f + 1)) ≤ x ^ 30)
    {level rank length halfGap size steps sourceRank conductor : ℕ}
    [NeZero conductor]
    (h_cyclotomic : ∀ x : (P.E stage), algebraMap (P.E stage) Ω x ∈ cycloField conductor)
    (h_length : 0 < length)
    (h_exponent : 2 * (PadicHodge.Lift.tameCupExponent rank ((rank + length) * rank)
      (halfGap ^ 2 + 1) (4 * length) : ℝ) ≤ 10 ^ 6 * ((steps : ℝ) / sourceRank) * size / length)
    (h_two : (2 : ℝ) ≤ size) (h_width : (30 : ℝ) * halfGap ^ 3 ≤ size)
    (h_count : (120 : ℝ) * halfGap ^ 6 ≤ size)
    (h_level_pos : 0 < level) (h_level : (level : ℝ) ≤ (size : ℝ) ^ 22)
    {q : Fin 2 → ℕ} {a : NumberField.RingOfIntegers (P.E stage)} {residueRank : ℕ}
    (h_splitNorm : P.IsSplitPrimeProductNorm stage q a) (h_residueRank : 1 ≤ residueRank)
    {ratioCoefficient ratioBound projectionBound : ℝ} (h_ratioCoefficient : 8 ≤ ratioCoefficient)
    (h_ratioBound : ratioCoefficient *
      log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) residueRank) + 2 ≤ ratioBound)
    (h_projectionBound :
      projectionDenominatorLogUpperBound (Core.numInfPlaces (P.E stage)) rank length halfGap
        steps sourceRank (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) residueRank)
        conductor size x ≤ projectionBound)
    {Φ : Type} [Fintype Φ] [Mul Φ] (disc : ℕ) [Fact disc.Prime]
    (placeOfInt : ℤ → Φ) (weight : Φ → ℕ) {scale : ℕ} {x₁ : ℝ}
    (hx₁ : 0 < x₁) (h_scaleSize : ⌈x₁⌉₊ ≤ scale)
    (h_weight : ∀ τ, (scale : ℝ) / x₁ ≤ weight τ)
    (h_weightUpper : ∀ τ, (weight τ : ℝ) ≤ scale)
    (dim : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    let f := Core.numInfPlaces (P.E stage)
    let groupOrder := residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) residueRank
    let oddBound := oddClassLengthBoundingInteger length h_cyclotomic
    let defect := tameDefectValuationCoefficient rank length halfGap
    let projection (p : ℕ) := projectionDenominatorValuationBudget length
      (twistedSelmerLengthBudget p f rank groupOrder ((1 / 2) ^ p)) ((1 / 2) ^ p)
      (localDefectPerRankBound f
        (tameCrystallineDefectBound p level defect steps sourceRank halfGap size))
      (ribetErrorAtGroupVal length f (padicValNat p oddBound) (padicValNat p groupOrder) halfGap)
      (padicValNat p groupOrder)
    let ratio (p : ℕ) := inverseRatioLogAtPrime p q ((1 / 2) ^ p)
    let primeSumLog (p : ℕ) :=
      ThetaFunction.localPrimeSumTotal disc p (fun e ↦ placeOfInt (-p ^ e)) weight * log p
    ∑ p ∈ T, chainReciprocalLocalLogBound dim steps length (ratio p)
        (liftReciprocalLocalLogBound dim rank sourceRank steps ((projection p : ℝ) * log p)
          (projectionPairingLogAtPrime p (Nat.card (StdClasses K)) (projection p)) (ratio p) (primeSumLog p)) ≤
    dim * (steps * sourceRank * ∑ τ : Φ, ClassField.weightedPrimeSum disc scale placeOfInt weight (weight τ) τ) +
      dim * (steps * (rank * projectionBound +
        (10 * steps * ratioBound + sourceRank * (projectionBound + 2 * ratioBound))) +
        chainRatioScalarLogBound steps length ratioBound) := by
  intro f groupOrder oddBound defect projection ratio primeSumLog
  obtain ⟨h_projection, h_pairing⟩ := sum_projectionAndPairingLog_le_of_size_bounds
    (groupOrder := groupOrder) hd G classRank h_rank h_K h_x h_basis h_index h_scale h_class
    h_cyclotomic h_length h_exponent h_two h_width h_count h_level_pos h_level T hT
  have h_ratio := (sum_inverseRatioLogAtPrime_le_residueLinearGroupOrder
    h_splitNorm h_residueRank h_ratioCoefficient T hT).trans h_ratioBound
  have h_primes := ThetaFunction.sum_localPrimeSumTotal_mul_log_le disc placeOfInt weight
    hx₁ h_scaleSize h_weight h_weightUpper T hT
  simp only [nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum] at h_primes
  refine (sum_chainReciprocalLocalLogBound_le T dim rank sourceRank steps length
    (fun p ↦ (projection p : ℝ) * log p)
    (fun p ↦ projectionPairingLogAtPrime p (Nat.card (StdClasses K)) (projection p))
    ratio primeSumLog (h_projection.trans h_projectionBound) (h_pairing.trans h_projectionBound)
    h_ratio h_primes).trans_eq ?_
  unfold chainRatioScalarLogBound
  ring

end ThetaLift
