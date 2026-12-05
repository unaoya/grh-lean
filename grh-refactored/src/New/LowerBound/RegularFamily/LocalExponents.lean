module

public import KeyTheorems.GoodTwists.LocalLoss.DefectBounds
public import KeyTheorems.GoodTwists.Denominators.TwistValuationBounds
public import KeyTheorems.GoodTwists.Denominators.ProjectionValuationBounds
public import NumberTheory.ClassField.NumberTheory.PrimeSums.PrimeValuationSums
public import NumberTheory.ProductFormula.RationalProductFormula
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.OddSha -- shake: keep
public import New.LowerBound.RegularFamily.SelmerHypothesesData
public import New.LowerBound.RegularFamily.LevelGroupOrders
public import New.LowerBound.RegularFamily.Statement
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds

/-!
# Primewise exponents and their sums for the good twists

Each prime has an allowance for inverse L-value ratios, an allowance for
clearing projections to lifted forms, and an allowance for main-pair line
pairings. The finite sums are estimated before comparison with the global budgets.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

namespace GoodTwists.Selmer

/-- The logarithms of the two integers in the local defect, with the same
coefficients as in `tameCrystallineDefectBound`. Formerly `New.Data.localDefectLogSum`. -/
noncomputable def localDefectLogSum (level tameCoefficient steps sourceRank halfGap size : ℕ) : ℝ :=
  tameCoefficient * log level +
    3 * 10 ^ 5 * ((steps : ℝ) / sourceRank) * log (crystallineLossInteger halfGap size)

/-- The logarithmic allowance for the odd classes.
Formerly `New.Data.oddClassLogBound`. -/
noncomputable def oddClassLogBound (conductor lengthBound classNumber : ℕ) : ℝ :=
  4 * (conductor + lengthBound + 3) ^ 27 * log 2 + log classNumber

/-- The product of the integers in a centered interval is bounded by the upper
endpoint to the interval's maximum length. Formerly `New.Selmer.prod_Ioc_natB_le_pow`. -/
lemma prod_Ioc_centered_le_pow (size width : ℕ) (h_pos : 0 < size + width) :
    ∏ k ∈ Finset.Ioc (size - width) (size + width), k ≤ (size + width) ^ (2 * width) := by
  have h_card : #(Finset.Ioc (size - width) (size + width)) ≤ 2 * width := by
    rw [Nat.card_Ioc]
    omega
  calc _ ≤ (size + width) ^ #(Finset.Ioc (size - width) (size + width)) :=
      prod_le_pow_card _ _ _ fun k hk ↦ (Finset.mem_Ioc.1 hk).2
    _ ≤ (size + width) ^ (2 * width) := Nat.pow_le_pow_right h_pos h_card

/-- Sum the local defect times `log p` over a finite set of primes.
Formerly `New.Selmer.sum_defectBound_mul_log_le`. -/
lemma sum_tameCrystallineDefectBound_mul_log_le (level tameCoefficient steps sourceRank halfGap size : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (tameCrystallineDefectBound p level tameCoefficient steps sourceRank halfGap size : ℝ) * log p ≤
      localDefectLogSum level tameCoefficient steps sourceRank halfGap size := by
  simpa only [localDefectLogSum, tameCrystallineDefectBound, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, crystallineLoss] using
    sum_mul_log_le_of_weighted_add T
      (ProductFormula.sum_padicValNat_mul_log_le T hT (a := level) le_rfl)
      (ProductFormula.sum_padicValNat_mul_log_le T hT (a := crystallineLossInteger halfGap size) le_rfl)
      (c := tameCoefficient) (d := 3 * 10 ^ 5 * ((steps : ℝ) / sourceRank))
      (by positivity) (by positivity)

/-- The weighted defect allowance includes the local-degree factor `4 * placeCount`. -/
lemma sum_localDefectPerRankBound_mul_log_le
    (placeCount level tameCoefficient steps sourceRank halfGap size : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (localDefectPerRankBound placeCount
      (tameCrystallineDefectBound p level tameCoefficient steps sourceRank halfGap size) : ℝ) * log p ≤
      4 * placeCount * localDefectLogSum level tameCoefficient steps sourceRank halfGap size := by
  calc
    _ = 4 * placeCount * ∑ p ∈ T,
        (tameCrystallineDefectBound p level tameCoefficient steps sourceRank halfGap size : ℝ) * log p := by
      simp [localDefectPerRankBound, mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_tameCrystallineDefectBound_mul_log_le level tameCoefficient steps sourceRank halfGap size T hT)
      (by positivity)

/-- The level term and the logarithm of the crystalline-loss integer are bounded
by `27 * size * log size` under the size comparisons for the centered interval. -/
lemma log_level_and_crystallineLossInteger_le {b h level : ℕ}
    (h_two : (2 : ℝ) ≤ b) (h_width : (30 : ℝ) * h ^ 3 ≤ b)
    (h_count : (120 : ℝ) * h ^ 6 ≤ b) (h_level : log level ≤ 22 * log b) :
    (b : ℝ) * log level + log (crystallineLossInteger h b) ≤ 27 * b * log b := by
  let K : ℕ := (2 * b).factorial * ((b + 30 * h ^ 3) ^ (60 * h ^ 3)) ^ h ^ 3
  have h_b : (0 : ℝ) < b := by linarith
  have h_natB : 0 < b := Nat.cast_pos.1 h_b
  have h_prod_pos : 0 < ∏ k ∈ Finset.Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k :=
    Finset.prod_pos fun k hk ↦ (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1
  have h_loss_pos : 0 < crystallineLossInteger h b := by
    unfold crystallineLossInteger
    exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos h_prod_pos _)
  have h_loss : crystallineLossInteger h b ≤ K := by
    have h_interval := prod_Ioc_centered_le_pow b (30 * h ^ 3)
      (Nat.add_pos_left h_natB _)
    have h_mul : 2 * (30 * h ^ 3) = 60 * h ^ 3 := by ring
    rw [h_mul] at h_interval
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_interval _)
  calc
    _ ≤ b * log level + log K := by
      exact add_le_add_right (log_le_log (Nat.cast_pos.mpr h_loss_pos) (Nat.cast_le.mpr h_loss)) _
    _ ≤ 27 * b * log b := ?_
  dsimp only [K]
  have h_log_nonneg : 0 ≤ log b := log_nonneg (by linarith)
  have h_window : (b : ℝ) + 30 * h ^ 3 ≤ 2 * b := by linarith
  have h_log_two : log (2 * (b : ℝ)) ≤ 2 * log b := by
    rw [log_mul (by norm_num) h_b.ne']
    linarith [log_le_log (by norm_num) h_two]
  have h_fact : log ((2 * b).factorial : ℕ) ≤ 4 * b * log b := by
    have hfac := log_le_log (Nat.cast_pos.2 (Nat.factorial_pos (2 * b)))
      (Nat.cast_le.2 (Nat.factorial_le_pow (2 * b)) : (_ : ℝ) ≤ _)
    push_cast at hfac
    rw [log_pow] at hfac
    push_cast at hfac
    have h_mul := mul_le_mul_of_nonneg_left h_log_two (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h_b.le)
    exact hfac.trans (by linarith only [h_mul])
  have h_prod : log ((((b + 30 * h ^ 3) ^ (60 * h ^ 3)) ^ h ^ 3 : ℕ) : ℝ) ≤ b * log b := by
    have h_log := (log_le_log (by positivity) h_window).trans h_log_two
    push_cast
    rw [log_pow, log_pow]
    push_cast
    calc
      _ ≤ (h : ℝ) ^ 3 * (60 * h ^ 3 * (2 * log b)) := by gcongr
      _ = (120 * h ^ 6) * log b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_count h_log_nonneg
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.2 (by positivity))]
  nlinarith [mul_le_mul_of_nonneg_left h_level h_b.le]

/-- Compare the logarithmic defect sum with a single multiple of the level and
crystalline terms. -/
lemma localDefectLogSum_le_mul {level tameCoefficient steps sourceRank halfGap size : ℕ}
    {factor : ℝ} (h_coeff : (tameCoefficient : ℝ) ≤ factor * size)
    (h_factor : 3 * 10 ^ 5 * ((steps : ℝ) / sourceRank) ≤ factor) :
    localDefectLogSum level tameCoefficient steps sourceRank halfGap size ≤
      factor * ((size : ℝ) * log level + log (crystallineLossInteger halfGap size)) := by
  calc
    _ ≤ (factor * size) * log level + factor * log (crystallineLossInteger halfGap size) := by
      unfold localDefectLogSum
      have h_level := log_natCast_nonneg level
      have h_crystalline := log_natCast_nonneg (crystallineLossInteger halfGap size)
      gcongr
    _ = _ := by ring

/-- The logarithmic tame and crystalline defect costs fit in a single bound
when the input sizes and the tame cup exponent satisfy the numerical comparisons.
Formerly `log_defectProduct_le` verified this on the standard level. -/
lemma localDefectLogSum_le_of_size_bounds
    {level rank length halfGap size steps sourceRank : ℕ}
    (h_length : 0 < length)
    (h_exponent : 2 * (PadicHodge.Lift.tameCupExponent rank ((rank + length) * rank)
      (halfGap ^ 2 + 1) (4 * length) : ℝ) ≤ 10 ^ 6 * ((steps : ℝ) / sourceRank) * size / length)
    (h_two : (2 : ℝ) ≤ size) (h_width : (30 : ℝ) * halfGap ^ 3 ≤ size)
    (h_count : (120 : ℝ) * halfGap ^ 6 ≤ size)
    (h_level_pos : 0 < level) (h_level : (level : ℝ) ≤ (size : ℝ) ^ 22) :
    localDefectLogSum level (tameDefectValuationCoefficient rank length halfGap)
      steps sourceRank halfGap size ≤ 10 ^ 6 * ((steps : ℝ) / sourceRank) * (27 * size * log size) := by
  have h_tame : (tameDefectValuationCoefficient rank length halfGap : ℝ) ≤
      10 ^ 6 * ((steps : ℝ) / sourceRank) * size := by
    rw [tameDefectValuationCoefficient]
    push_cast
    rw [mul_comm (length : ℝ)]
    exact (le_div_iff₀ (Nat.cast_pos.2 h_length)).1 h_exponent
  have h_log : log level ≤ 22 * log size := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (Nat.cast_pos.2 h_level_pos) h_level
  have h_factor : 3 * 10 ^ 5 * ((steps : ℝ) / sourceRank) ≤ 10 ^ 6 * ((steps : ℝ) / sourceRank) := by
    gcongr
    norm_num
  exact (localDefectLogSum_le_mul h_tame h_factor).trans
    (mul_le_mul_of_nonneg_left (log_level_and_crystallineLossInteger_le h_two h_width h_count h_log)
      (by positivity))

/-- Taking the logarithm of the odd-class size estimate gives its logarithmic allowance. -/
lemma log_oddClassLengthBoundingInteger_le
    {bound conductor lengthBound classNumber : ℕ} (h_class : classNumber ≠ 0)
    (h_size : bound ≤ 2 ^ (4 * (conductor + lengthBound + 3) ^ 27) * classNumber) :
    log bound ≤ oddClassLogBound conductor lengthBound classNumber :=
  calc
    _ ≤ log (2 ^ (4 * (conductor + lengthBound + 3) ^ 27) * classNumber : ℕ) := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [Nat.cast_nonneg (α := ℝ) bound]) (Nat.cast_le.2 h_size)
    _ = _ := by
      unfold oddClassLogBound
      push_cast
      rw [log_mul (by positivity) (mod_cast h_class), log_pow]
      push_cast
      ring

/-- The inverse-ratio valuation allowance uses the level prime different from `p`.
Formerly `New.Selmer.inverseRatioValuationBound`. -/
noncomputable def inverseRatioValuationAwayFromPrime (p : ℕ) (prime : Fin 2 → ℕ)
    (ramification : NNReal) : NNReal :=
  inverseRatioValuationAtLevelPrime p (prime (offPrimeLevelIndex prime p)) ramification

/-- The Ribet error using the common group-order valuation for separation and
the test-point budget. The exponent `22` accounts for the prime triangle's
multiplicity, bounded by `halfGap ^ 21`, and the allowance at each place.
Formerly `New.Selmer.denominatorError`. -/
def ribetErrorAtGroupVal (length placeCount oddVal groupVal halfGap : ℕ) : ℕ :=
  ribetError length (4 * placeCount) oddVal groupVal (halfGap * groupVal)
    (halfGap ^ 22 * groupVal)

open scoped Classical in
/-- The least positive integer of the size given by the cyclotomic bound whose
valuations control the lengths of the odd classes over a CM subfield. At
exponent zero it bounds the length of the unramified homomorphisms.
Formerly `New.Selmer.oddClassLengthBoundingInteger`. -/
noncomputable def oddClassLengthBoundingInteger
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {conductor : ℕ} [NeZero conductor] (lengthBound : ℕ)
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor) : ℕ :=
  Nat.find (exists_length_shaOdd_le conductor lengthBound E h_cyclotomic)

open scoped Classical in
/-- The least odd-class length bound is nonzero.
Formerly `New.Selmer.oddClassLengthBoundingInteger_ne_zero`. -/
lemma oddClassLengthBoundingInteger_ne_zero
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {conductor : ℕ} [NeZero conductor] (lengthBound : ℕ)
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor) :
    oddClassLengthBoundingInteger lengthBound h_cyclotomic ≠ 0 :=
  (Nat.find_spec (exists_length_shaOdd_le conductor lengthBound E h_cyclotomic)).1

/-- The inverse-ratio sum is bounded by the two level-prime contributions and
the geometric contribution. Formerly `New.Data.regularRatioLogSumBound`. -/
noncomputable def inverseRatioLogSumBound (prime : Fin 2 → ℕ) : ℝ :=
  4 * (log (prime 0 - 1 : ℕ) + log (prime 1 - 1 : ℕ)) + 2

/-- The inverse-ratio valuation allowance measured on the logarithmic scale. -/
noncomputable def inverseRatioLogAtPrime (p : ℕ) (prime : Fin 2 → ℕ) (ramification : NNReal) : ℝ :=
  inverseRatioValuationAwayFromPrime p prime ramification * log p

/-- Sum the inverse-ratio bounds once the ramification contribution is at most two.
Formerly `New.Data.sum_regularRatioLogBound_le`. -/
lemma sum_inverseRatioLogAtPrime_le (prime : Fin 2 → ℕ) (ramification : ℕ → NNReal)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (h_ram : ∑ p ∈ T, (ramification p : ℝ) * log p ≤ 2) :
    ∑ p ∈ T, inverseRatioLogAtPrime p prime (ramification p) ≤ inverseRatioLogSumBound prime := by
  let v₀ (p : ℕ) : ℝ := padicValNat p (prime 0 - 1)
  let v₁ (p : ℕ) : ℝ := padicValNat p (prime 1 - 1)
  have h_val (p : ℕ) :
      (padicValNat p (prime (offPrimeLevelIndex prime p) - 1) : ℝ) ≤ v₀ p + v₁ p := by
    generalize offPrimeLevelIndex prime p = i
    fin_cases i
    · exact le_add_of_nonneg_right (by unfold v₁; positivity)
    · exact le_add_of_nonneg_left (by unfold v₀; positivity)
  have h_pair : ∑ p ∈ T, (v₀ p + v₁ p) * log p ≤
      log (prime 0 - 1 : ℕ) + log (prime 1 - 1 : ℕ) := by
    simpa only [v₀, v₁, one_mul] using sum_mul_log_le_of_weighted_add T
      (ProductFormula.sum_padicValNat_mul_log_le T hT (a := prime 0 - 1) le_rfl)
      (ProductFormula.sum_padicValNat_mul_log_le T hT (a := prime 1 - 1) le_rfl)
      (c := 1) (d := 1) zero_le_one zero_le_one
  calc
    _ ≤ ∑ p ∈ T, (4 * (v₀ p + v₁ p) + (ramification p : ℝ)) * log p := by
      refine sum_le_sum fun p hp ↦ ?_
      have h_log : 0 ≤ log (p : ℝ) := log_nonneg (Nat.one_le_cast.2 (hT p hp).pos)
      unfold inverseRatioLogAtPrime
      push_cast [inverseRatioValuationAwayFromPrime, inverseRatioValuationAtLevelPrime]
      gcongr
      exact h_val p
    _ ≤ inverseRatioLogSumBound prime := by
      simpa only [inverseRatioLogSumBound, one_mul] using
        sum_mul_log_le_of_weighted_add T h_pair
          h_ram (c := 4) (d := 1) (by norm_num) zero_le_one

/-- The two level-prime contributions are controlled by the group order.
Formerly part of `New.Data.regularRatioLogSumBound_le_x₁`. -/
lemma inverseRatioLogSumBound_le_of_dvd (prime : Fin 2 → ℕ) (groupOrder : ℕ)
    (h_group : 0 < groupOrder) (h_prime : ∀ i, 1 < prime i)
    (h_dvd : ∀ i, prime i - 1 ∣ groupOrder) {coefficient : ℝ} (h_coeff : 8 ≤ coefficient) :
    inverseRatioLogSumBound prime ≤ coefficient * log groupOrder + 2 := by
  have h_order (i : Fin 2) : log (prime i - 1 : ℕ) ≤ log groupOrder :=
    log_le_log (Nat.cast_pos.2 (Nat.sub_pos_of_lt (h_prime i)))
      (Nat.cast_le.2 (Nat.le_of_dvd h_group (h_dvd i)))
  have h_log : 0 ≤ log (groupOrder : ℝ) := log_nonneg (Nat.one_le_cast.2 h_group)
  calc
    _ ≤ 8 * log groupOrder + 2 := by
      unfold inverseRatioLogSumBound
      linarith [h_order 0, h_order 1]
    _ ≤ _ := by gcongr

/-- A projection pairing has the projection cost and the class-number valuation. -/
noncomputable def projectionPairingLogAtPrime (p classNumber : ℕ) (projection : NNReal) : ℝ :=
  ((projection : ℝ) + padicValNat p classNumber) * log p

/-- The class-number term can be added after taking the logarithmic projection bound.
Formerly `New.Data.mainPairProjectionPairingLogBound_eq_add`. -/
lemma projectionPairingLogAtPrime_eq_add (p classNumber : ℕ) (projection : NNReal) :
    projectionPairingLogAtPrime p classNumber projection =
      (projection : ℝ) * log p + padicValNat p classNumber * log p :=
  add_mul _ _ _

/-- The sum of the class-number valuations adds at most its logarithm.
Formerly `New.Data.sum_mainPairProjectionPairingLogBound_le`. -/
lemma sum_projectionPairingLogAtPrime_le (classNumber : ℕ) (projection : ℕ → NNReal)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {bound : ℝ}
    (h_proj : ∑ p ∈ T, (projection p : ℝ) * log p ≤ bound) :
    ∑ p ∈ T, projectionPairingLogAtPrime p classNumber (projection p) ≤ bound + log classNumber := by
  simp only [projectionPairingLogAtPrime_eq_add, sum_add_distrib]
  exact add_le_add h_proj (ProductFormula.sum_padicValNat_mul_log_le T hT (a := classNumber) le_rfl)

/-- The coefficient of the log of the level group order in the projection allowance.
Formerly `New.Data.projectionGroupOrderLogCoefficient`. -/
noncomputable def projectionGroupOrderLogCoefficient (placeCount rank length halfGap : ℕ) : ℝ :=
  (4 * placeCount + 3) * rank + 8 * placeCount * length + 3 +
    (4 * length + 1) * halfGap ^ 22 + halfGap

/-- Enlarging the rank term by the length factor gives the coefficient used in
the numerical projection denominator budget. -/
lemma projectionGroupOrderLogCoefficient_le_with_length (placeCount rank length halfGap : ℕ) :
    projectionGroupOrderLogCoefficient placeCount rank length halfGap ≤
      (1 + 2 * (length : ℝ)) * (4 * placeCount + 3) * rank + 8 * placeCount * length + 3 +
        (4 * length + 1) * halfGap ^ 22 + halfGap := by
  unfold projectionGroupOrderLogCoefficient
  have h_length : (0 : ℝ) ≤ length := by positivity
  have h_rank : (0 : ℝ) ≤ (4 * placeCount + 3) * rank := by positivity
  have h_factor : (1 : ℝ) ≤ 1 + 2 * length := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right h_factor h_rank]

/-- The Ribet error when separation and the test-point budget are multiples of the
group-order valuation. Formerly `New.Selmer.denominatorError_eq`. -/
lemma ribetError_eq_of_groupVal (length placeCount oddVal groupVal halfGap : ℕ) :
    ribetError length (4 * placeCount) oddVal groupVal (halfGap * groupVal)
      (halfGap ^ 22 * groupVal) =
      length * oddVal + 8 * placeCount * length * groupVal + 2 * groupVal +
        ((4 * length + 1) * halfGap ^ 22 + halfGap) * groupVal := by
  unfold ribetError
  ring

open scoped Classical in
/-- The least bound for the odd classes has the size bound of the cyclotomic
existence theorem. Formerly `New.Selmer.oddClassLengthBoundingInteger_le`. -/
lemma oddClassLengthBoundingInteger_le_of_cyclotomic
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {conductor lengthBound : ℕ} [NeZero conductor]
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor) :
    oddClassLengthBoundingInteger lengthBound h_cyclotomic ≤
      2 ^ (4 * (conductor + lengthBound + 3) ^ 27) * NumberField.classNumber E :=
  (Nat.find_spec (exists_length_shaOdd_le conductor lengthBound E h_cyclotomic)).2.1

/-- Sum the allowances for clearing projection denominators over a finite set of primes.
The local defect and the group-order valuation are bounded by the product formula. The
odd-class contribution uses the cyclotomic bound, and the geometric contribution uses
the sum of `2⁻ᵖ log p`. -/
lemma sum_projectionDenominatorValuationBudget_mul_log_le
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {conductor : ℕ} [NeZero conductor]
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor)
    (placeCount rank length halfGap level steps sourceRank size groupOrder : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    let oddBound := oddClassLengthBoundingInteger length h_cyclotomic
    let defect := tameDefectValuationCoefficient rank length halfGap
    ∑ p ∈ T,
      (projectionDenominatorValuationBudget length
        (twistedSelmerLengthBudget p placeCount rank groupOrder ((1 / 2) ^ p)) ((1 / 2) ^ p)
        (localDefectPerRankBound placeCount
          (tameCrystallineDefectBound p level defect steps sourceRank halfGap size))
        (ribetErrorAtGroupVal length placeCount (padicValNat p oddBound)
          (padicValNat p groupOrder) halfGap) (padicValNat p groupOrder) : ℝ) * log p ≤
      4 * placeCount * localDefectLogSum level defect steps sourceRank halfGap size +
        projectionGroupOrderLogCoefficient placeCount rank length halfGap * log groupOrder +
        length * oddClassLogBound conductor length (NumberField.classNumber E) + (1 + 2 * length) * 2 := by
  intro oddBound defect
  let a := projectionGroupOrderLogCoefficient placeCount rank length halfGap
  have ha : 0 ≤ a := by
    unfold a projectionGroupOrderLogCoefficient
    positivity
  have h_group := ProductFormula.sum_padicValNat_mul_log_le T hT (a := groupOrder) le_rfl
  have h_odd := (ProductFormula.sum_padicValNat_mul_log_le T hT (a := oddBound) le_rfl).trans
    (log_oddClassLengthBoundingInteger_le (NumberField.classNumber_ne_zero E)
      (oddClassLengthBoundingInteger_le_of_cyclotomic (lengthBound := length) h_cyclotomic))
  calc
    _ = (∑ p ∈ T, (localDefectPerRankBound placeCount
            (tameCrystallineDefectBound p level defect steps sourceRank halfGap size) : ℝ) * log p) +
        a * (∑ p ∈ T, (padicValNat p groupOrder : ℝ) * log p) +
        length * (∑ p ∈ T, (padicValNat p oddBound : ℝ) * log p) +
        (1 + 2 * length) * (∑ p ∈ T, (1 / 2 : ℝ) ^ p * log p) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      push_cast [projectionDenominatorValuationBudget, ribetErrorAtGroupVal, ribetError_eq_of_groupVal,
        twistedSelmerLengthBudget, a, projectionGroupOrderLogCoefficient]
      ring
    _ ≤ _ := by
      grw [sum_localDefectPerRankBound_mul_log_le placeCount level defect steps sourceRank halfGap size T hT,
        h_group, h_odd, sum_half_pow_mul_log_le T]

/-- The logarithm of the number of rank-one classes at a level containing a
principal congruence level is bounded by the short-basis and index estimates.
Formerly `log_card_stdClasses_le` used the standard rank-one level. -/
lemma log_card_rankOneStdClasses_le_of_shortBasis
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
lemma projectionDenominatorLogSum_le_of_size_bounds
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
    let coeff : ℝ := (1 + 2 * (length : ℝ)) * (4 * f + 3) * rank + 8 * f * length + 3 +
      (4 * length + 1) * halfGap ^ 22 + halfGap
    4 * f * localDefectLogSum level (tameDefectValuationCoefficient rank length halfGap)
        steps sourceRank halfGap size +
      projectionGroupOrderLogCoefficient f rank length halfGap * log groupOrder +
      length * oddClassLogBound conductor length (NumberField.classNumber E) +
      (1 + 2 * (length : ℝ)) * 2 + log (Nat.card (StdClasses K)) ≤
      4 * 10 ^ 6 * 27 * (f * ((steps : ℝ) / sourceRank) * size * log size) +
        coeff * log groupOrder +
        length * (4 * (conductor + length + 3) ^ 27 * log 2 + x ^ 30) +
        x ^ 30 + (1 + 2 * (length : ℝ)) * 2 := by
  intro f coeff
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
    _ = _ := by ring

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
    let coeff : ℝ := (1 + 2 * (length : ℝ)) * (4 * f + 3) * rank + 8 * f * length + 3 +
      (4 * length + 1) * halfGap ^ 22 + halfGap
    let budget := 4 * 10 ^ 6 * 27 * (f * ((steps : ℝ) / sourceRank) * size * log size) +
        coeff * log groupOrder +
        length * (4 * (conductor + length + 3) ^ 27 * log 2 + x ^ 30) +
        x ^ 30 + (1 + 2 * (length : ℝ)) * 2
    (∑ p ∈ T, (projection p : ℝ) * log p) ≤ budget ∧
    (∑ p ∈ T, projectionPairingLogAtPrime p (Nat.card (StdClasses K)) (projection p)) ≤ budget := by
  intro f oddBound defect projection coeff budget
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

namespace New.Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

variable {P : Parameters}

/-- The geometric tolerance for the ramification of a twist at `p`. -/
noncomputable def twistRamificationAllowance (p : ℕ) : NNReal := (1 / 2) ^ p

variable (D : Data P) (p : ℕ)

/-- The sum of the tame loss at the level and the crystalline loss at `p`, before
multiplying by the local-degree allowance. -/
noncomputable abbrev defectBound (p : ℕ) : NNReal :=
  tameCrystallineDefectBound p D.M
    (tameDefectValuationCoefficient D.r D.t D.halfGap) D.m D.k D.halfGap D.natB

/-- The number `loc_p = 4 f defect_p`: a bound, per unit of rank, for the local defect above `p`.
Here `f = D.f` is the number of infinite places of `E`, and `defect_p = defectBound D p` is an
explicit number that depends only on `D` and `p`. -/
noncomputable abbrev localDefectBound : NNReal :=
  GoodTwists.Selmer.localDefectPerRankBound D.f (defectBound D p)

/-- The local-defect, twisted Selmer length, ramification, Ribet, and stabiliser allowances
for a projection, per unit rank. The ramification allowance has coefficient `2 t`, one
for each occurrence counted by the rank difference in the Ribet estimate.
The former name `clearingBound` referred to clearing the projection denominators with an
endomorphism. -/
noncomputable abbrev projectionDenominatorValuationBound : NNReal :=
  let groupVal := padicValNat p D.chosenGroupOrder
  let oddBound := oddClassLengthBoundingInteger D.t (P.algebraMap_mem_cycloField (s := D.towerExp))
  projectionDenominatorValuationBudget D.t
    (twistedSelmerLengthBudget p D.f D.r D.chosenGroupOrder (twistRamificationAllowance p))
    (twistRamificationAllowance p) (localDefectBound D p)
    (ribetErrorAtGroupVal D.t D.f (padicValNat p oddBound) groupVal D.halfGap) groupVal

end New.Selmer

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The logarithmic allowance for an inverse ratio at the prime `p`. -/
noncomputable def regularRatioLogBound (p : ℕ) : ℝ :=
  GoodTwists.Selmer.inverseRatioLogAtPrime p D.levelPrime (twistRamificationAllowance p)

/-- The logarithmic allowance for clearing a projection at the prime `p`. -/
noncomputable def regularProjectionLogBound (p : ℕ) : ℝ := projectionDenominatorValuationBound D p * log p

/-- The allowance for a main-pair projection pairing includes the valuation of the rank-one
class number.
The former name `regularDenominatorBound` referred to the bound for the rank-one line in the
family of twists. -/
noncomputable def mainPairProjectionPairingLogBound (p : ℕ) : ℝ :=
  GoodTwists.Selmer.projectionPairingLogAtPrime p
    (Nat.card (StdClasses (n := Unit) D.chosenLevel)) (projectionDenominatorValuationBound D p)

/-- The sum of the local-defect, group-order, odd-class and geometric allowances. -/
noncomputable def regularProjectionLogSumBound : ℝ :=
  4 * D.f * GoodTwists.Selmer.localDefectLogSum D.M
      (GoodTwists.Selmer.tameDefectValuationCoefficient D.r D.t D.halfGap) D.m D.k D.halfGap D.natB +
    GoodTwists.Selmer.projectionGroupOrderLogCoefficient D.f D.r D.t D.halfGap * log D.chosenGroupOrder +
    D.t * (GoodTwists.Selmer.oddClassLogBound D.cyclotomicConductor D.t (NumberField.classNumber D.E)) + (1 + 2 * D.t) * 2

end New.Data
