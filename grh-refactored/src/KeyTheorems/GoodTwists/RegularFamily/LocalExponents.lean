module

public import KeyTheorems.GoodTwists.LocalLoss.DefectBounds
public import KeyTheorems.GoodTwists.Denominators.TwistValuationBounds
public import KeyTheorems.GoodTwists.Denominators.ProjectionValuationBounds
public import NumberTheory.ClassField.NumberTheory.PrimeSums.PrimeValuationSums
public import NumberTheory.ProductFormula.RationalProductFormula
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.OddSha -- shake: keep

/-!
# Primewise logarithmic allowances for the good twists

The local defect, inverse L-value ratios, and projection denominators give
primewise costs. Product-formula and odd-class bounds control their sums.
-/

open ClassField NumberFields NumberField Selmer Finset Real
open ClassField.Selmer

@[expose] public section



namespace GoodTwists.Selmer

/-- The logarithms of the two integers in the local defect, with the same
coefficients as in `tameCrystallineDefectBound`. -/
noncomputable def localDefectLogSum (level tameCoefficient steps sourceRank halfGap size : ℕ) : ℝ :=
  tameCoefficient * log level +
    3 * 10 ^ 5 * ((steps : ℝ) / sourceRank) * log (crystallineLossInteger halfGap size)

/-- The logarithmic allowance for the odd classes. -/
noncomputable def oddClassLogBound (conductor lengthBound classNumber : ℕ) : ℝ :=
  4 * (conductor + lengthBound + 3) ^ 27 * log 2 + log classNumber

/-- The product of the integers in a centered interval is bounded by the upper
endpoint to the interval's maximum length. -/
private lemma prod_Ioc_centered_le_pow (size width : ℕ) (h_pos : 0 < size + width) :
    ∏ k ∈ Finset.Ioc (size - width) (size + width), k ≤ (size + width) ^ (2 * width) := by
  have h_card : #(Finset.Ioc (size - width) (size + width)) ≤ 2 * width := by
    rw [Nat.card_Ioc]
    omega
  calc _ ≤ (size + width) ^ #(Finset.Ioc (size - width) (size + width)) :=
      prod_le_pow_card _ _ _ fun k hk ↦ (Finset.mem_Ioc.1 hk).2
    _ ≤ (size + width) ^ (2 * width) := Nat.pow_le_pow_right h_pos h_card

/-- A valuation at a prime vanishes off the prime factors of the integer. -/
private lemma padicValNat_eq_zero_of_notMem_primeFactors {p a : ℕ}
    (hp : p.Prime) (ha : p ∉ a.primeFactors) : padicValNat p a = 0 := by
  by_cases h_zero : a = 0
  · simp [h_zero]
  · exact padicValNat.eq_zero_of_not_dvd fun h ↦ ha (Nat.mem_primeFactors.mpr ⟨hp, h, h_zero⟩)

/-- Only the prime factors of the integer contribute to the weighted valuation sum. -/
private lemma sum_padicValNat_mul_log_eq_inter_primeFactors
    (a : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (padicValNat p a : ℝ) * log p =
      ∑ p ∈ T ∩ a.primeFactors, (padicValNat p a : ℝ) * log p := by
  rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hPa : p ∈ a.primeFactors
  · simp only [ite_eq_left hPa]
  · simp only [ite_eq_right hPa, padicValNat_eq_zero_of_notMem_primeFactors (hT p hp) hPa,
      Nat.cast_zero, zero_mul]

private lemma sum_padicValNat_mul_log_inter_primeFactors_le
    (a : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T ∩ a.primeFactors, (padicValNat p a : ℝ) * log p ≤ log a :=
  ProductFormula.sum_padicValNat_mul_log_le _ (fun p hp ↦ hT p (Finset.mem_inter.mp hp).1) le_rfl

/-- The sum of the valuations on the prime factors of the level is at most its logarithm. -/
lemma sum_levelValuation_mul_log_le (level : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T ∩ level.primeFactors, (padicValNat p level : ℝ) * log p ≤ log level :=
  sum_padicValNat_mul_log_inter_primeFactors_le level T hT

/-- The sum of crystalline losses on the prime factors of the crystalline-loss integer. -/
lemma sum_crystallineLoss_mul_log_le (halfGap size : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T ∩ (crystallineLossInteger halfGap size).primeFactors,
      (crystallineLoss halfGap size p : ℝ) * log p ≤ log (crystallineLossInteger halfGap size) := by
  simpa only [crystallineLoss, NNReal.coe_natCast] using
    sum_padicValNat_mul_log_inter_primeFactors_le (crystallineLossInteger halfGap size) T hT

/-- The sum of the valuations on the prime factors of the group order. -/
lemma sum_groupOrderValuation_mul_log_le (groupOrder : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T ∩ groupOrder.primeFactors, (padicValNat p groupOrder : ℝ) * log p ≤ log groupOrder :=
  sum_padicValNat_mul_log_inter_primeFactors_le groupOrder T hT

/-- The sum of the valuations on the prime factors of the class number. -/
lemma sum_classNumberValuation_mul_log_le (classNumber : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T ∩ classNumber.primeFactors, (padicValNat p classNumber : ℝ) * log p ≤ log classNumber :=
  sum_padicValNat_mul_log_inter_primeFactors_le classNumber T hT

/-- Sum the local defect times `log p` over a finite set of primes. -/
private lemma sum_tameCrystallineDefectBound_mul_log_le (level tameCoefficient steps sourceRank halfGap size : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (tameCrystallineDefectBound p level tameCoefficient steps sourceRank halfGap size : ℝ) * log p ≤
      localDefectLogSum level tameCoefficient steps sourceRank halfGap size := by
  have h_level := sum_levelValuation_mul_log_le level T hT
  rw [← sum_padicValNat_mul_log_eq_inter_primeFactors level T hT] at h_level
  have h_crystalline := sum_crystallineLoss_mul_log_le halfGap size T hT
  simp only [crystallineLoss] at h_crystalline
  rw [← sum_padicValNat_mul_log_eq_inter_primeFactors (crystallineLossInteger halfGap size) T hT]
    at h_crystalline
  simpa only [localDefectLogSum, tameCrystallineDefectBound, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, crystallineLoss] using
    sum_mul_log_le_of_weighted_add T
      h_level h_crystalline
      (c := tameCoefficient) (d := 3 * 10 ^ 5 * ((steps : ℝ) / sourceRank))
      (by positivity) (by positivity)

/-- The weighted defect allowance includes the local-degree factor `4 * placeCount`. -/
private lemma sum_localDefectPerRankBound_mul_log_le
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
private lemma log_level_and_crystallineLossInteger_le {b h level : ℕ}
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
private lemma localDefectLogSum_le_mul {level tameCoefficient steps sourceRank halfGap size : ℕ}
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
when the input sizes and the tame cup exponent satisfy the numerical comparisons. -/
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
private lemma log_oddClassLengthBoundingInteger_le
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

/-- The inverse-ratio valuation allowance uses the level prime different from `p`. -/
noncomputable def inverseRatioValuationAwayFromPrime (p : ℕ) (prime : Fin 2 → ℕ)
    (ramification : NNReal) : NNReal :=
  inverseRatioValuationAtLevelPrime p (prime (offPrimeLevelIndex prime p)) ramification

/-- The Ribet error using the common group-order valuation for separation and
the test-point budget. The exponent `22` accounts for the prime triangle's
multiplicity, bounded by `halfGap ^ 21`, and the allowance at each place. -/
def ribetErrorAtGroupVal (length placeCount oddVal groupVal halfGap : ℕ) : ℕ :=
  ribetError length (4 * placeCount) oddVal groupVal (halfGap * groupVal)
    (halfGap ^ 22 * groupVal)

open scoped Classical in
/-- The least positive integer of the size given by the cyclotomic bound whose
valuations control the lengths of the odd classes over a CM subfield. At
exponent zero it bounds the length of the unramified homomorphisms. -/
noncomputable def oddClassLengthBoundingInteger
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {conductor : ℕ} [NeZero conductor] (lengthBound : ℕ)
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor) : ℕ :=
  Nat.find (exists_length_shaOdd_le conductor lengthBound E h_cyclotomic)

open scoped Classical in
/-- The least odd-class length bound is nonzero. -/
lemma oddClassLengthBoundingInteger_ne_zero
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {conductor : ℕ} [NeZero conductor] (lengthBound : ℕ)
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor) :
    oddClassLengthBoundingInteger lengthBound h_cyclotomic ≠ 0 :=
  (Nat.find_spec (exists_length_shaOdd_le conductor lengthBound E h_cyclotomic)).1

/-- The inverse-ratio sum is bounded by the two level-prime contributions and
the geometric contribution. -/
noncomputable def inverseRatioLogSumBound (prime : Fin 2 → ℕ) : ℝ :=
  4 * (log (prime 0 - 1 : ℕ) + log (prime 1 - 1 : ℕ)) + 2

/-- The inverse-ratio valuation allowance measured on the logarithmic scale. -/
noncomputable def inverseRatioLogAtPrime (p : ℕ) (prime : Fin 2 → ℕ) (ramification : NNReal) : ℝ :=
  inverseRatioValuationAwayFromPrime p prime ramification * log p

/-- For one choice of level prime, sum the valuations at primes dividing its predecessor. -/
lemma sum_levelPrimePredecessorValuation_mul_log_le (prime : Fin 2 → ℕ) (i : Fin 2)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ (T.filter fun p ↦ offPrimeLevelIndex prime p = i) ∩ (prime i - 1).primeFactors,
      (padicValNat p (prime i - 1) : ℝ) * log p ≤ log (prime i - 1 : ℕ) :=
  sum_padicValNat_mul_log_inter_primeFactors_le (prime i - 1) _
    (fun p hp ↦ hT p (Finset.mem_filter.mp hp).1)

/-- Sum the inverse-ratio bounds once the ramification contribution is at most two. -/
lemma sum_inverseRatioLogAtPrime_le (prime : Fin 2 → ℕ) (ramification : ℕ → NNReal)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (h_ram : ∑ p ∈ T, (ramification p : ℝ) * log p ≤ 2) :
    ∑ p ∈ T, inverseRatioLogAtPrime p prime (ramification p) ≤ inverseRatioLogSumBound prime := by
  let v (p : ℕ) : ℝ := padicValNat p (prime (offPrimeLevelIndex prime p) - 1)
  have h_split : ∑ p ∈ T, v p * log p =
      (∑ p ∈ T.filter (fun p ↦ offPrimeLevelIndex prime p = 0),
        (padicValNat p (prime 0 - 1) : ℝ) * log p) +
      ∑ p ∈ T.filter (fun p ↦ offPrimeLevelIndex prime p = 1),
        (padicValNat p (prime 1 - 1) : ℝ) * log p := by
    simp only [Finset.sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    dsimp only [v]
    generalize offPrimeLevelIndex prime p = i
    fin_cases i <;> simp
  have h_prime (i : Fin 2) :
      ∑ p ∈ T.filter (fun p ↦ offPrimeLevelIndex prime p = i),
        (padicValNat p (prime i - 1) : ℝ) * log p ≤ log (prime i - 1 : ℕ) := by
    rw [sum_padicValNat_mul_log_eq_inter_primeFactors (prime i - 1) _
      (fun p hp ↦ hT p (Finset.mem_filter.mp hp).1)]
    exact sum_levelPrimePredecessorValuation_mul_log_le prime i T hT
  have h_pair : ∑ p ∈ T, v p * log p ≤ log (prime 0 - 1 : ℕ) + log (prime 1 - 1 : ℕ) := by
    rw [h_split]
    exact add_le_add (h_prime 0) (h_prime 1)
  simpa only [inverseRatioLogAtPrime, inverseRatioValuationAwayFromPrime, inverseRatioValuationAtLevelPrime,
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, v, inverseRatioLogSumBound,
    one_mul] using
    sum_mul_log_le_of_weighted_add T h_pair h_ram (c := 4) (d := 1) (by norm_num) zero_le_one

/-- The two level-prime contributions are controlled by the group order. -/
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

/-- The class-number term can be added after taking the logarithmic projection bound. -/
lemma projectionPairingLogAtPrime_eq_add (p classNumber : ℕ) (projection : NNReal) :
    projectionPairingLogAtPrime p classNumber projection =
      (projection : ℝ) * log p + padicValNat p classNumber * log p :=
  add_mul _ _ _

/-- The sum of the class-number valuations adds at most its logarithm. -/
lemma sum_projectionPairingLogAtPrime_le (classNumber : ℕ) (projection : ℕ → NNReal)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {bound : ℝ}
    (h_proj : ∑ p ∈ T, (projection p : ℝ) * log p ≤ bound) :
    ∑ p ∈ T, projectionPairingLogAtPrime p classNumber (projection p) ≤ bound + log classNumber := by
  simp only [projectionPairingLogAtPrime_eq_add, sum_add_distrib]
  rw [sum_padicValNat_mul_log_eq_inter_primeFactors classNumber T hT]
  exact add_le_add h_proj (sum_classNumberValuation_mul_log_le classNumber T hT)

/-- The coefficient of the log of the level group order in the projection allowance. -/
noncomputable def projectionGroupOrderLogCoefficient (placeCount rank length halfGap : ℕ) : ℝ :=
  (4 * placeCount + 3) * rank + 8 * placeCount * length + 3 +
    (4 * length + 1) * halfGap ^ 22 + halfGap

/-- The coefficient of `log groupOrder` with the rank term enlarged by `1 + 2 * length`. -/
noncomputable abbrev projectionGroupOrderLogCoefficientWithLength
    (placeCount rank length halfGap : ℕ) : ℝ :=
  (1 + 2 * (length : ℝ)) * (4 * placeCount + 3) * rank + 8 * placeCount * length + 3 +
    (4 * length + 1) * halfGap ^ 22 + halfGap

/-- The projection denominator log bound adds the local defect, the level group,
the odd class bound, and the rank-one class contribution. -/
noncomputable abbrev projectionDenominatorLogUpperBound
    (placeCount rank length halfGap steps sourceRank groupOrder conductor : ℕ) (size x : ℝ) : ℝ :=
  4 * 10 ^ 6 * 27 * (placeCount * ((steps : ℝ) / sourceRank) * size * log size) +
    projectionGroupOrderLogCoefficientWithLength placeCount rank length halfGap * log groupOrder +
    length * (4 * (conductor + length + 3) ^ 27 * log 2 + x ^ 30) +
    x ^ 30 + (1 + 2 * (length : ℝ)) * 2

/-- Enlarging the rank term by the length factor gives the coefficient used in
the numerical projection denominator budget. -/
lemma projectionGroupOrderLogCoefficient_le_with_length (placeCount rank length halfGap : ℕ) :
    projectionGroupOrderLogCoefficient placeCount rank length halfGap ≤
      projectionGroupOrderLogCoefficientWithLength placeCount rank length halfGap := by
  unfold projectionGroupOrderLogCoefficient projectionGroupOrderLogCoefficientWithLength
  have h_length : (0 : ℝ) ≤ length := by positivity
  have h_rank : (0 : ℝ) ≤ (4 * placeCount + 3) * rank := by positivity
  have h_factor : (1 : ℝ) ≤ 1 + 2 * length := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right h_factor h_rank]

/-- The Ribet error when separation and the test-point budget are multiples of the
group-order valuation. -/
private lemma ribetError_eq_of_groupVal (length placeCount oddVal groupVal halfGap : ℕ) :
    ribetError length (4 * placeCount) oddVal groupVal (halfGap * groupVal)
      (halfGap ^ 22 * groupVal) =
      length * oddVal + 8 * placeCount * length * groupVal + 2 * groupVal +
        ((4 * length + 1) * halfGap ^ 22 + halfGap) * groupVal := by
  unfold ribetError
  ring

open scoped Classical in
/-- The least bound for the odd classes has the size bound of the cyclotomic
existence theorem. -/
private lemma oddClassLengthBoundingInteger_le_of_cyclotomic
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {conductor lengthBound : ℕ} [NeZero conductor]
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor) :
    oddClassLengthBoundingInteger lengthBound h_cyclotomic ≤
      2 ^ (4 * (conductor + lengthBound + 3) ^ 27) * NumberField.classNumber E :=
  (Nat.find_spec (exists_length_shaOdd_le conductor lengthBound E h_cyclotomic)).2.1

/-- Sum the valuations over the prime factors of the odd class bound. -/
lemma sum_oddClassBoundValuation_mul_log_le
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {conductor : ℕ} [NeZero conductor]
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor) (length : ℕ)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    let a := oddClassLengthBoundingInteger length h_cyclotomic
    ∑ p ∈ T ∩ a.primeFactors, (padicValNat p a : ℝ) * log p ≤
      oddClassLogBound conductor length (NumberField.classNumber E) := by
  intro a
  exact (sum_padicValNat_mul_log_inter_primeFactors_le a T hT).trans
    (log_oddClassLengthBoundingInteger_le (NumberField.classNumber_ne_zero E)
      (oddClassLengthBoundingInteger_le_of_cyclotomic (lengthBound := length) h_cyclotomic))

/-- The geometric tolerance for the ramification of a twist at `p`. -/
noncomputable def twistRamificationAllowance (p : ℕ) : NNReal := (1 / 2) ^ p

/-- Away from the factors supporting the integral costs, only the geometric
ramification allowance contributes to the projection budget. -/
lemma projectionDenominatorValuationBudget_eq_geometric_of_notMem_primeFactors
    {p level halfGap size groupOrder oddBound : ℕ}
    (length placeCount rank tameCoefficient steps sourceRank : ℕ)
    (hp : p.Prime) (h_level : p ∉ level.primeFactors)
    (h_crys : p ∉ (crystallineLossInteger halfGap size).primeFactors)
    (h_group : p ∉ groupOrder.primeFactors) (h_odd : p ∉ oddBound.primeFactors) :
    projectionDenominatorValuationBudget length
      (twistedSelmerLengthBudget p placeCount rank groupOrder (twistRamificationAllowance p))
      (twistRamificationAllowance p)
      (localDefectPerRankBound placeCount
        (tameCrystallineDefectBound p level tameCoefficient steps sourceRank halfGap size))
      (ribetErrorAtGroupVal length placeCount (padicValNat p oddBound)
        (padicValNat p groupOrder) halfGap) (padicValNat p groupOrder) =
      (1 + 2 * (length : NNReal)) * (1 / 2 : NNReal) ^ p := by
  simp [projectionDenominatorValuationBudget, twistedSelmerLengthBudget, localDefectPerRankBound,
    tameCrystallineDefectBound, crystallineLoss, ribetErrorAtGroupVal, ribetError,
    twistRamificationAllowance, padicValNat_eq_zero_of_notMem_primeFactors hp h_level,
    padicValNat_eq_zero_of_notMem_primeFactors hp h_crys,
    padicValNat_eq_zero_of_notMem_primeFactors hp h_group,
    padicValNat_eq_zero_of_notMem_primeFactors hp h_odd, add_mul]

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
  have h_group := sum_groupOrderValuation_mul_log_le groupOrder T hT
  rw [← sum_padicValNat_mul_log_eq_inter_primeFactors groupOrder T hT] at h_group
  have h_odd := sum_oddClassBoundValuation_mul_log_le h_cyclotomic length T hT
  change ∑ p ∈ T ∩ oddBound.primeFactors, (padicValNat p oddBound : ℝ) * log p ≤ _ at h_odd
  rw [← sum_padicValNat_mul_log_eq_inter_primeFactors oddBound T hT] at h_odd
  calc
    _ = (∑ p ∈ T, (localDefectPerRankBound placeCount
            (tameCrystallineDefectBound p level defect steps sourceRank halfGap size) : ℝ) * log p) +
        a * (∑ p ∈ T, (padicValNat p groupOrder : ℝ) * log p) +
        length * (∑ p ∈ T, (padicValNat p oddBound : ℝ) * log p) +
        (1 + 2 * length) * (∑ p ∈ T, (1 / 2 : ℝ) ^ p * log p) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      by_cases h_off : p ∉ level.primeFactors ∧
          p ∉ (crystallineLossInteger halfGap size).primeFactors ∧
          p ∉ groupOrder.primeFactors ∧ p ∉ oddBound.primeFactors
      · obtain ⟨h_level, h_crys, h_group, h_odd⟩ := h_off
        have hp_prime := hT p hp
        have h_geometric := congrArg (fun x : NNReal ↦ (x : ℝ))
          (projectionDenominatorValuationBudget_eq_geometric_of_notMem_primeFactors
            length placeCount rank defect steps sourceRank hp_prime h_level h_crys h_group h_odd)
        push_cast [twistRamificationAllowance] at h_geometric
        rw [h_geometric]
        simp [localDefectPerRankBound, tameCrystallineDefectBound, crystallineLoss, mul_assoc,
          padicValNat_eq_zero_of_notMem_primeFactors hp_prime h_level,
          padicValNat_eq_zero_of_notMem_primeFactors hp_prime h_crys,
          padicValNat_eq_zero_of_notMem_primeFactors hp_prime h_group,
          padicValNat_eq_zero_of_notMem_primeFactors hp_prime h_odd]
      · push_cast [projectionDenominatorValuationBudget, ribetErrorAtGroupVal, ribetError_eq_of_groupVal,
          twistedSelmerLengthBudget, a, projectionGroupOrderLogCoefficient]
        ring
    _ ≤ _ := by
      grw [sum_localDefectPerRankBound_mul_log_le placeCount level defect steps sourceRank halfGap size T hT,
        h_group, h_odd, sum_half_pow_mul_log_le T]

end GoodTwists.Selmer
