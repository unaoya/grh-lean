module

public import New.UpperBound.Divisibility.PrimeLossTotals
import Foundations.Analysis.General.Analysis.WeightedFloor

/-!
# Support and rounding of the integral gains

The integer gain `g_p = ⌊gain p - allowedLoss p⌋` can be nonzero at the small nonsplit primes
and the level prime. The logarithmically weighted sum of `gain p - g_p` is at most
`errorUnit + b`. At the level prime `N`, the unrounded gain vanishes, so the difference
there accounts for the level loss and rounding.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Real Finset

variable {P : Parameters} (D : Data P)

/-- The integer gain exponent is zero outside the small nonsplit primes and the level prime. -/
lemma gainExponent_eq_zero_of_notMem (p : ℕ) [Fact p.Prime]
    (hp : p ∉ D.smallNonsplitPrimes ∪ {D.N}) : D.gainExponent p = 0 := by
  obtain ⟨h_notMem, hN⟩ := (notMem_union.mp hp)
  have h_free : IsLossFreePrime P.d D.N D.x₁ p :=
    ⟨by simpa using hN, chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem⟩
  simp [gainExponent, D.gain_eq_zero h_free.2, allowedLoss, h_notMem, h_free.1]

/-- Weight the unrounded gains and integer gain exponents by `log p`. The difference
of the two sums is at most `D.errorUnit + D.b`. The integer sum includes the level prime,
where the unrounded gain is zero. -/
lemma sum_gain_mul_log_sub_sum_gainExponent_mul_log_le :
    (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) -
      (∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.gainExponent p : ℝ) * log p) ≤
    D.errorUnit + D.b := by
  -- The level `N` is at least `x₁`, so it has no gain.
  have h_gain : ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, D.gain p * log p := by
    refine sum_subset subset_union_left fun p hp hp_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hp).resolve_left hp_notMem),
      D.gain_eq_zero (.inl (Parameters.chiK_eq_one_of_modEq_one D.N_modEq_one)), zero_mul]
  rw [h_gain]
  have h_floor := Analysis.sum_mul_sub_sum_floor_sub_mul_le
    (D.smallNonsplitPrimes ∪ {D.N}) D.gain D.allowedLoss (fun p : ℕ ↦ log p)
    (fun p hp ↦ log_nonneg (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hp).one_le))
  exact h_floor.trans (add_le_add (D.sum_allowedLoss_mul_log_le _)
    D.sum_log_smallNonsplitPrimes_union_le)

end New.Data

end
