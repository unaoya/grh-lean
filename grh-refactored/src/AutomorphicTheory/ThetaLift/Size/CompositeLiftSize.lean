module

public import AutomorphicTheory.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Chains.CompositeLogErrors
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaLift.Kernels.RowSize
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum
public import Representations.SchurModule.YoungDiagram.General.TowerWeights
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.Size.ChainSize

/-!
# Archimedean bounds for composite lifts

The comparison of row costs gives the contribution of restriction. The remaining
jet terms and the short-basis count bound the logarithmic cost of a lift chain.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

open Finset Real in
/-- The total row cost after subtracting the branching exponents at level `N`
is bounded by the prime main term, the row slack, and the long-row excess. -/
lemma _root_.ThetaLift.sum_rowSize_sub_branchingWeightSumDiff_mul_log_le
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Mul Φ]
    {d a k t m halfGap shortBound N : ℕ} [Fact d.Prime]
    (places : Finset Φ) (placeOfInt : ℤ → Φ) (weight : Φ → ℕ)
    (q primeMain : ℝ) {x₁ : ℝ} (hx : 0 < x₁) (hxa : ⌈x₁⌉₊ ≤ a)
    (h_weight : ∀ τ, (a : ℝ) / x₁ ≤ weight τ ∧ (weight τ : ℝ) ≤ a)
    (hq : 1 ≤ q) (hk : 1 < k) (h_even : Even k) (h_odd : Odd t)
    (h_gap : k + t + 1 ≤ halfGap)
    (h_slack : m * (2 * halfGap) + halfGap ≤ halfGap ^ 2)
    (h_short : ∀ τ, weight τ ≤ shortBound) (h_total : shortBound + halfGap ^ 2 ≤ a) :
    let rank := columnStageRank k t
    let long := firstRowExcessAt places a
    let liftWeight (τ : Φ) := liftWeightAt (weight τ) halfGap
    let columns := columnCountsAt k t (2 * halfGap) (fun τ ↦ liftWeight τ 1) long
    let col (τ : Φ) (p : ℕ) := highestWeightEntry (rank m) p
      (doubledColumnParameterAt k t (long τ) (liftWeight τ) p)
    let row (τ : Φ) (p : ℕ) := highestWeightEntry (rank m - 1) p
      (doubledRowParameterAt k t (targetParameterAt k (weight τ) halfGap) (liftWeight τ) p)
    let size (j : ℕ) := rowSizeSumAt (rank j) (rank (j + 1)) columns (jetRowSize q)
    let gain (p : ℕ) := gainAtPrime d p m k a places (fun e ↦ placeOfInt (-p ^ e)) weight
    (∑ j ∈ range m, size j) - (∑ τ : Φ, branchingWeightSumDiff (rank m) (col τ) (row τ) : ℝ) * log N ≤
      m * k * ClassField.directionAmount d a placeOfInt weight (jetRowSize q) -
        m * (∑ τ ∈ places, (weightedPrimeSum d a placeOfInt weight a τ - primeMain)) +
        2 * ∑ p ∈ ThetaFunction.smallNonsplitPrimes d x₁, gain p * log p
        + rowSizeSlackAt m (Fintype.card Φ) shortBound (rank m) halfGap (rowSizeBoxCostAt (2 * a) q)
        + Fintype.card Φ * (m * halfGap) * log N
        + #places * (m * (jetRowSize q a - primeMain) - a * log N) := by
  intro rank long liftWeight columns col row size gain
  have h_rows := ThetaLift.sum_tower_rowSizeSumAt_le places a k t m halfGap shortBound weight q
    hq hk h_gap h_slack h_short h_total
  have h_exponent (τ : Φ) : branchingWeightSumDiff (rank m) (col τ) (row τ) =
      (long τ : ℤ) - m * halfGap :=
    branchingWeightSumDiff_eq_firstRowExcess_sub k t m (weight τ) halfGap (long τ)
      (col τ) (row τ) (Nat.zero_lt_of_lt hk) h_even
      (two_mul_highestWeightEntry_doubledColumnParameterAt h_even h_odd (long τ) (liftWeight τ) m)
      (two_mul_highestWeightEntry_doubledRowParameterAt (Nat.zero_lt_of_lt hk) h_even h_odd
        h_gap (weight τ) (long τ) m)
  have h_branch := sum_branchingWeightSumDiff_eq places a m halfGap (rank m) col row h_exponent
  have h_cancel := ThetaFunction.directionAmount_sub_remainder_add_two_mul_sum_gain_eq (d := d)
    a m k places placeOfInt weight (jetRowSize q) primeMain hx hxa h_weight
  rw [h_branch]
  calc
    _ ≤ _ - (#places * a - Fintype.card Φ * (m * halfGap)) * log N :=
      sub_le_sub_right h_rows _
    _ = _ := by linear_combination -h_cancel

section SizeBound

open Finset Matrix NumberField Real

/-- Subtracting the baseline row cost leaves the vacuum, the jet variables and
the diagram weights in the one-stage norm exponent. -/
private lemma jetMapConjugateExponentAt_sub_half_rowSize {Φ : Type} [Fintype Φ]
    (vacuum : ℝ) (sourceRank targetRank a : ℕ)
    (ranks : Φ → ℕ) (columns : Φ → ℕ → ℕ) (jetSize : ℕ → ℝ) :
    ThetaLift.jetMapConjugateExponentAt vacuum sourceRank targetRank a ranks columns jetSize -
      rowSizeSumAt sourceRank targetRank columns jetSize / 2 =
        vacuum + Fintype.card Φ * (targetRank * sourceRank) * log (2 * ((a : ℝ) + 1) + 2) +
          (∑ τ : Φ, ∑ i ∈ range sourceRank, (diagramWeight ranks columns (τ, i) : ℝ) / (a + 1)) / 2 := by
  unfold ThetaLift.jetMapConjugateExponentAt
  ring

/-- With all diagram weights at most `W`, the excess over half the baseline row
cost is at most the vacuum term plus the jet-variable term and
`card Φ * sourceRank * (W / (a + 1)) / 2`. -/
lemma _root_.ThetaLift.jetMapConjugateExponentAt_sub_half_rowSize_le
    {Φ : Type} [Fintype Φ] (vacuum : ℝ) (sourceRank targetRank a : ℕ)
    (ranks : Φ → ℕ) (columns : Φ → ℕ → ℕ) (jetSize : ℕ → ℝ) {W : ℕ}
    (hWeight : ∀ τ i, diagramWeight ranks columns (τ, i) ≤ W) :
    jetMapConjugateExponentAt vacuum sourceRank targetRank a ranks columns jetSize -
      rowSizeSumAt sourceRank targetRank columns jetSize / 2 ≤
        vacuum + Fintype.card Φ * (targetRank * sourceRank) * log (2 * ((a : ℝ) + 1) + 2) +
          Fintype.card Φ * sourceRank * ((W : ℝ) / (a + 1)) / 2 := by
  rw [jetMapConjugateExponentAt_sub_half_rowSize]
  have h_sum :
      (∑ τ : Φ, ∑ i ∈ range sourceRank, (diagramWeight ranks columns (τ, i) : ℝ) / (a + 1)) ≤
        ∑ _τ : Φ, ∑ _i ∈ range sourceRank, (W : ℝ) / (a + 1) :=
    sum_le_sum fun τ _ ↦ sum_le_sum fun i _ ↦
      div_le_div_of_nonneg_right (Nat.cast_le.2 (hWeight τ i)) (by positivity)
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right h_sum (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
  simp only [sum_const, card_univ, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- For the lift tower, the row lengths are at most `2 * a`. Subtracting half of
the baseline row cost leaves the vacuum, jet variables and the bounded row excess. -/
lemma _root_.ThetaLift.jetMapConjugateExponentAt_sub_half_rowSize_le_of_towerBounds
    {Φ : Type} [Fintype Φ] {a k t m halfGap shortBound j : ℕ}
    (vacuum : ℝ) (short long : Φ → ℕ) (jetSize : ℕ → ℝ)
    (hk : 1 < k) (hGap : k + t + 1 ≤ halfGap)
    (hRowSlack : m * (2 * halfGap) + halfGap ≤ halfGap ^ 2)
    (hLong : ∀ τ, long τ ≤ a) (hShort : ∀ τ, short τ ≤ shortBound)
    (hTotal : shortBound + halfGap ^ 2 ≤ a) (hj : j < m) :
    jetMapConjugateExponentAt vacuum (columnStageRank k t j) (columnStageRank k t (j + 1)) a
        (fun _ : Φ ↦ columnStageRank k t (j + 1))
        (columnCountsAt k t (2 * halfGap) (fun τ ↦ liftWeightAt (short τ) halfGap 1) long) jetSize -
      rowSizeSumAt (columnStageRank k t j) (columnStageRank k t (j + 1))
        (columnCountsAt k t (2 * halfGap) (fun τ ↦ liftWeightAt (short τ) halfGap 1) long) jetSize / 2 ≤
      vacuum + Fintype.card Φ * (columnStageRank k t (j + 1) * columnStageRank k t j) *
        log (2 * ((a : ℝ) + 1) + 2) +
      Fintype.card Φ * columnStageRank k t j * (((2 * a : ℕ) : ℝ) / (a + 1)) / 2 := by
  refine ThetaLift.jetMapConjugateExponentAt_sub_half_rowSize_le (W := 2 * a) _ _ _ _ _ _ _ ?_
  intro τ i
  exact (diagramWeight_le_rowMainLength_add_halfGap_sq k t m halfGap short long
    hk hGap hRowSlack hj τ i).trans
    (ThetaLift.rowMainLength_add_halfGap_sq_le k a halfGap shortBound (long τ) (short τ) i
      (hLong τ) (hShort τ) hTotal)

/-- With a principal level at each stage, the logarithmic chain cost is at most
`2 * (m * classLog + C + ∑ j < m, (jet j - row j / 2))`, where `classLog`
comes from the short-basis count at modulus `G`. -/
lemma _root_.ThetaLift.chainCombinationLogError_le_of_principalLevels
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (K : ∀ j, Subgroup (Gf E (n j))) [∀ j, IsLevel (K j)]
    (m r : ℕ) (δ : 𝓞 E) {G d : ℕ} [NeZero G] [NeZero d]
    (h_conductor : (d : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (h_div : δ ∣ (G : 𝓞 E))
    (h_principal : ∀ j : Fin m, principalLevel (n j) δ ≤ K j)
    (h_rank : ∀ j : Fin m, Fintype.card (n j) ≤ r)
    (C : ℝ) (jet row : ℕ → ℝ) :
    let f := Core.numInfPlaces E
    let c : ℕ := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
    let classLog := (4 * f * r ^ 2 : ℕ) * log c + (2 * f * r ^ 2 : ℕ) * log G
    ThetaLift.chainCombinationLogError K m C jet row ≤
      2 * (m * classLog + C + ∑ j ∈ range m, (jet j - row j / 2)) := by
  intro f c classLog
  let classes (j : Fin m) := Fintype.card (StdClasses (K j))
  have h_classes (j : Fin m) : (classes j : ℝ) ≤ exp classLog := by
    have h_level : principalLevel (n j) (G : 𝓞 E) ≤ K j :=
      (principalLevel_le_of_dvd h_div).trans (h_principal j)
    have h_count : Nat.card (StdClasses (K j)) ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) :=
      UnitaryGroups.Space.card_stdClasses_le_shortBasis_mul_pow h_conductor G r (h_rank j) h_level
    unfold classes
    rw [← Nat.card_eq_fintype_card]
    calc
      _ ≤ (c : ℝ) ^ (4 * f * r ^ 2) * (G : ℝ) ^ (2 * f * r ^ 2) := by exact_mod_cast h_count
      _ = exp classLog := by
        unfold classLog
        rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
          exp_log (Nat.cast_pos.2 (NeZero.pos G))]
  have h_pos : (0 : ℝ) < (∏ j, classes j : ℕ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ Fintype.card_pos)
  have h_class : log (↑(∏ j, classes j) : ℝ) ≤ m * classLog := by
    apply (log_le_iff_le_exp h_pos).2
    rw [exp_nat_mul]
    grw [Nat.cast_prod, h_classes, prod_const, card_univ, Fintype.card_fin]
  rw [ThetaLift.chainCombinationLogError, ThetaLift.chainLogClassCount, Fintype.card_pi]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h_class le_rfl) le_rfl) (by norm_num)

/-- The excess logarithmic cost of the composite lift is the sum of row
slack, chain expansion, restriction and the excess from the long rows. -/
noncomputable def _root_.ThetaLift.compositeLiftLogError
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (K : ∀ j, Subgroup (Gf E (n j))) [∀ j, IsLevel (K j)]
    (m : ℕ) (C : ℝ) (jet row : ℕ → ℝ) (slack restriction longRows : ℝ) : ℝ :=
  slack + chainCombinationLogError K m C jet row + restriction + longRows

end SizeBound

end
