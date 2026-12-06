module

public import AutomorphicTheory.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents

/-! # Logarithmic bounds for lift projections and rank-one pairings -/

open AutomorphicForm ClassField CyclotomicTower Finset NumberFields PadicHodge Real Selmer UnitaryGroups

@[expose] public section

open GoodTwists

open Rows

namespace GoodTwists.Selmer

/-- The logarithm of the number of rank-one classes at a level containing a
principal congruence level is bounded by the short-basis and index estimates.
Formerly `log_card_stdClasses_le` used the standard rank-one level. -/
private lemma log_card_rankOneStdClasses_le_of_shortBasis
    {E : Type} [Field E] [CMType E] {d : ℕ} [NeZero d]
    (hd : (d : NumberField.RingOfIntegers E) ∈ differentIdeal ℤ (NumberField.RingOfIntegers E))
    {K : Subgroup (Gf E Unit)} (G rank : ℕ) [NeZero G]
    (h_rank : 1 ≤ rank) (h_K : principalLevel Unit (G : NumberField.RingOfIntegers E) ≤ K)
    {x : ℝ} (h_x : 0 ≤ x)
    (h_basis : let f := Core.numInfPlaces E
      let c : ℕ := 1 + 2 * (6 * d * (f * rank) ^ 2) ^ 3
      (4 * f * rank ^ 2 : ℕ) * Real.log c ≤ x ^ 29)
    (h_index : (2 * Core.numInfPlaces E * rank ^ 2 : ℕ) ≤ x ^ 29)
    (h_scale : x ^ 29 * (1 + Real.log G) ≤ x ^ 30) :
    log (Nat.card (StdClasses K)) ≤ x ^ 30 := by
  by_cases h_card : Nat.card (StdClasses K) = 0
  · simpa only [h_card, Nat.cast_zero, Real.log_zero] using (pow_nonneg h_x 30)
  have h_count := UnitaryGroups.Space.card_stdClasses_le_exp_add_log_of_shortBasis
    (B₀ := x ^ 29) (B₁ := x ^ 29) hd G rank
    (by simpa only [Fintype.card_unit] using h_rank) h_K h_basis h_index
  calc
    log (Nat.card (StdClasses K)) ≤ x ^ 29 + x ^ 29 * Real.log G :=
      (log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero h_card))).2 h_count
    _ = x ^ 29 * (1 + Real.log G) := by ring
    _ ≤ x ^ 30 := h_scale

open NumberField in
/-- The projection and rank-one class costs fit in the numerical budget under
the local-defect, discriminant and short-basis size hypotheses. -/
private lemma projectionDenominatorLogSum_le_of_size_bounds
    {E : Type} [Field E] [CMType E] {d : ℕ} [NeZero d]
    (hd : (d : NumberField.RingOfIntegers E) ∈ differentIdeal ℤ (NumberField.RingOfIntegers E))
    {K : Subgroup (Gf E Unit)} (G classRank : ℕ) [NeZero G]
    (h_rank : 1 ≤ classRank) (h_K : principalLevel Unit (G : NumberField.RingOfIntegers E) ≤ K)
    {x : ℝ} (h_x : 0 ≤ x)
    (h_basis : let f := Core.numInfPlaces E
      let c : ℕ := 1 + 2 * (6 * d * (f * classRank) ^ 2) ^ 3
      (4 * f * classRank ^ 2 : ℕ) * log c ≤ x ^ 29)
    (h_index : (2 * Core.numInfPlaces E * classRank ^ 2 : ℕ) ≤ x ^ 29)
    (h_scale : x ^ 29 * (1 + log G) ≤ x ^ 30)
    (h_class : let f := Core.numInfPlaces E
      log ((2 ^ (2 * f) * (rootDiscr E ^ f) ^ 2) ^ (2 * f + 1)) ≤ x ^ 30)
    {level rank length halfGap size steps sourceRank groupOrder conductor : ℕ}
    (h_length : 0 < length)
    (h_exponent : 2 * (PadicHodge.Lift.tameCupExponent rank ((rank + length) * rank)
      (halfGap ^ 2 + 1) (4 * length) : ℝ) ≤ 10 ^ 6 * ((steps : ℝ) / sourceRank) * size / length)
    (h_two : (2 : ℝ) ≤ size) (h_width : (30 : ℝ) * halfGap ^ 3 ≤ size)
    (h_count : (120 : ℝ) * halfGap ^ 6 ≤ size)
    (h_level_pos : 0 < level) (h_level : (level : ℝ) ≤ (size : ℝ) ^ 22) :
    let f := Core.numInfPlaces E
    4 * f * localDefectLogSum level (tameDefectValuationCoefficient rank length halfGap)
        steps sourceRank halfGap size +
      projectionGroupOrderLogCoefficient f rank length halfGap * log groupOrder +
      length * oddClassLogBound conductor length (NumberField.classNumber E) +
      (1 + 2 * (length : ℝ)) * 2 + log (Nat.card (StdClasses K)) ≤
      projectionDenominatorLogUpperBound f rank length halfGap steps sourceRank groupOrder conductor size x := by
  intro f
  let coeff := projectionGroupOrderLogCoefficientWithLength f rank length halfGap
  have h_defect := localDefectLogSum_le_of_size_bounds h_length h_exponent h_two h_width h_count
    h_level_pos h_level
  have h_coeff : projectionGroupOrderLogCoefficient f rank length halfGap ≤ coeff :=
    projectionGroupOrderLogCoefficient_le_with_length f rank length halfGap
  have h_classNumber := NumberFields.log_classNumber_le (E := E) h_class
  have h_rankOne := log_card_rankOneStdClasses_le_of_shortBasis hd G classRank h_rank h_K
    h_x h_basis h_index h_scale
  have h_log := log_natCast_nonneg groupOrder
  calc
    _ ≤ 4 * f * (10 ^ 6 * ((steps : ℝ) / sourceRank) * (27 * size * log size)) +
        coeff * log groupOrder +
        length * (4 * (conductor + length + 3) ^ 27 * log 2 + x ^ 30) +
        (1 + 2 * (length : ℝ)) * 2 + x ^ 30 := by
      unfold oddClassLogBound
      grw [h_defect, h_coeff, h_classNumber, h_rankOne]
    _ = _ := by unfold projectionDenominatorLogUpperBound; ring

open NumberField in
/-- Bound the prime sums for the projection and the rank-one pairing by the
same numerical budget, deriving both from the cyclotomic valuation bound and
the short-basis estimate for the classes. -/
lemma sum_projectionAndPairingLog_le_of_size_bounds
    {E : Type} [Field E] [CMType E] [Algebra E Ω] {d : ℕ} [NeZero d]
    (hd : (d : NumberField.RingOfIntegers E) ∈ differentIdeal ℤ (NumberField.RingOfIntegers E))
    {K : Subgroup (Gf E Unit)} (G classRank : ℕ) [NeZero G]
    (h_rank : 1 ≤ classRank) (h_K : principalLevel Unit (G : NumberField.RingOfIntegers E) ≤ K)
    {x : ℝ} (h_x : 0 ≤ x)
    (h_basis : let f := Core.numInfPlaces E
      let c : ℕ := 1 + 2 * (6 * d * (f * classRank) ^ 2) ^ 3
      (4 * f * classRank ^ 2 : ℕ) * log c ≤ x ^ 29)
    (h_index : (2 * Core.numInfPlaces E * classRank ^ 2 : ℕ) ≤ x ^ 29)
    (h_scale : x ^ 29 * (1 + log G) ≤ x ^ 30)
    (h_class : let f := Core.numInfPlaces E
      log ((2 ^ (2 * f) * (rootDiscr E ^ f) ^ 2) ^ (2 * f + 1)) ≤ x ^ 30)
    {level rank length halfGap size steps sourceRank groupOrder conductor : ℕ}
    [NeZero conductor]
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor)
    (h_length : 0 < length)
    (h_exponent : 2 * (PadicHodge.Lift.tameCupExponent rank ((rank + length) * rank)
      (halfGap ^ 2 + 1) (4 * length) : ℝ) ≤ 10 ^ 6 * ((steps : ℝ) / sourceRank) * size / length)
    (h_two : (2 : ℝ) ≤ size) (h_width : (30 : ℝ) * halfGap ^ 3 ≤ size)
    (h_count : (120 : ℝ) * halfGap ^ 6 ≤ size)
    (h_level_pos : 0 < level) (h_level : (level : ℝ) ≤ (size : ℝ) ^ 22)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    let f := Core.numInfPlaces E
    let oddBound := oddClassLengthBoundingInteger length h_cyclotomic
    let defect := tameDefectValuationCoefficient rank length halfGap
    let projection (p : ℕ) := projectionDenominatorValuationBudget length
      (twistedSelmerLengthBudget p f rank groupOrder ((1 / 2) ^ p)) ((1 / 2) ^ p)
      (localDefectPerRankBound f
        (tameCrystallineDefectBound p level defect steps sourceRank halfGap size))
      (ribetErrorAtGroupVal length f (padicValNat p oddBound) (padicValNat p groupOrder) halfGap)
      (padicValNat p groupOrder)
    let budget := projectionDenominatorLogUpperBound f rank length halfGap steps sourceRank groupOrder conductor size x
    (∑ p ∈ T, (projection p : ℝ) * log p) ≤ budget ∧
    (∑ p ∈ T, projectionPairingLogAtPrime p (Nat.card (StdClasses K)) (projection p)) ≤ budget := by
  intro f oddBound defect projection budget
  have h_proj := sum_projectionDenominatorValuationBudget_mul_log_le
    h_cyclotomic f rank length halfGap level steps sourceRank size groupOrder T hT
  have h_budget := projectionDenominatorLogSum_le_of_size_bounds hd G classRank h_rank h_K
    h_x h_basis h_index h_scale h_class h_length h_exponent h_two h_width h_count h_level_pos h_level
    (groupOrder := groupOrder) (conductor := conductor)
  have h_pairing := sum_projectionPairingLogAtPrime_le (Nat.card (StdClasses K))
    projection T hT h_proj
  exact ⟨h_proj.trans
      ((le_add_of_nonneg_right (log_natCast_nonneg (Nat.card (StdClasses K)))).trans h_budget), h_pairing.trans h_budget⟩

end GoodTwists.Selmer
