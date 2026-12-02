module

public import New.NumberTheory.PrimeSums.PrimeLossBounds

/-!
# Support and rounding of the integral gains

For `g_p = ⌊gain p - allowedLoss p⌋`, the sum of `g_p log p` over the small non-split primes
and the level prime differs from the unrounded gain by at most `errorUnit + b` in the direction
needed for the main inequality. The exponent is zero at every other prime.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Real Finset

variable {P : Parameters} (D : Data P)

/-- The integral gain exponent vanishes outside its finite set of primes. -/
lemma gainExponent_eq_zero_of_notMem (p : ℕ) [Fact p.Prime]
    (hp : p ∉ D.smallNonsplitPrimes ∪ {D.N}) : D.gainExponent p = 0 := by
  obtain ⟨h_notMem, hN⟩ := (notMem_union.mp hp)
  have h_cases : chiK P.d p = 1 ∨ D.x₁ ≤ p :=
    chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem
  simp [gainExponent, D.gain_eq_zero h_cases, D.divisibilityError_eq_zero (by simpa using hN) h_cases]

/-- The summed gains before rounding exceed the summed integral gains by at most
`errorUnit + b`, including any loss at the level prime. -/
lemma sum_gain_mul_log_sub_sum_gainExponent_mul_log_le :
    (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) -
      (∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.gainExponent p : ℝ) * log p) ≤
    D.errorUnit + D.b := by
  -- The level `N` is at least `x₁`, so it has no gain.
  have h_gain : ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, D.gain p * log p := by
    refine sum_subset subset_union_left fun p hp hp_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hp).resolve_left hp_notMem),
      D.gain_eq_zero (.inr D.le_of_hasLogBound), zero_mul]
  rw [h_gain, ← sum_sub_distrib]
  calc
    _ = ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.gain p - D.gainExponent p) * log p := by
      simp only [sub_mul]
    _ ≤ ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.allowedLoss p + 1) * log p := by
      refine sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_ ?_
      · unfold gainExponent
        linarith [Int.sub_one_lt_floor (D.gain p - D.allowedLoss p)]
      · exact log_nonneg (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hp).one_le)
    _ ≤ D.errorUnit + D.b := by
      simp only [add_mul, one_mul, sum_add_distrib]
      exact add_le_add (D.sum_allowedLoss_mul_log_le _) D.sum_log_smallNonsplitPrimes_union_le

end New.Data

end
