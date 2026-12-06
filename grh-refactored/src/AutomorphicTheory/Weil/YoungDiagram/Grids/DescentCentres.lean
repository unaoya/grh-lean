module

public import AutomorphicTheory.Weil.YoungDiagram.Parameters.GridCentres
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import Representations.DiscreteSeries.YoungDiagram.General.GridParameters

/-! # Order and size of the doubled target parameter -/

open SchurModule

@[expose] public section


namespace DiscreteSeries

/-- The doubled entries have the reverse order of their basis numbers. -/
lemma paramWAt_lt_iff {I : Type*} {r : ℕ} (number : I ≃ Fin r)
    {target : ℕ → ℤ} (h_target : StrictAnti target) {a b : I} :
    paramWAt number target a < paramWAt number target b ↔ number b < number a := by
  simpa [paramWAt] using h_target.lt_iff_gt (a := (number a : ℕ)) (b := (number b : ℕ))

/-- The initial block and the tail of the doubled target parameter are bounded
by ten times the lift weight at stage `2 * m`. -/
lemma abs_paramWAt_le {I : Type*} {r : ℕ} (number : I ≃ Fin r)
    (k m weight halfGap bound : ℕ) (h_rank : r + 1 = k + m)
    (hk : k ≤ halfGap)
    (h_bound : 10 * liftWeightAt weight halfGap (2 * m) ≤ bound) (i : I) :
    |paramWAt number (targetParameterAt k weight halfGap) i| ≤ (bound : ℤ) := by
  have h_top := halfGap_le_liftWeightAt weight halfGap (2 * m)
  have h_number := (number i).isLt
  rw [paramWAt, targetParameterAt_eq, abs_le]
  split_ifs with h_initial
  · omega
  · have h_stage : (number i : ℕ) + 2 - k ≤ 2 * m := by omega
    have h_weight : liftWeightAt weight halfGap ((number i : ℕ) + 2 - k) ≤
        liftWeightAt weight halfGap (2 * m) := by
      simp only [liftWeightAt, shiftedWeightAt]
      gcongr
    omega

/-- A real bound for the lift weight gives the same estimate with the ceiling
of twenty times the size parameter. -/
lemma abs_paramWAt_le_of_liftWeight_le {I : Type*} {r : ℕ} (number : I ≃ Fin r)
    (k m weight halfGap bound : ℕ) (b : ℝ) (h_rank : r + 1 = k + m) (hk : k ≤ halfGap)
    (h_weight : (liftWeightAt weight halfGap (2 * m) : ℝ) ≤ 2 * b)
    (h_bound : ⌈20 * b⌉₊ ≤ bound) (i : I) :
    |paramWAt number (targetParameterAt k weight halfGap) i| ≤ (bound : ℤ) := by
  apply abs_paramWAt_le number k m weight halfGap bound h_rank hk _ i
  refine le_trans ?_ h_bound
  rify
  linarith [Nat.le_ceil (20 * b)]

end DiscreteSeries
