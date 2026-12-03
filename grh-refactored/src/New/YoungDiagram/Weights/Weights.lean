module

public import New.YoungDiagram.Weights.WeightParameters

/-!
# The branching exponent of the definite weights

`branchExponent` is the sum of the entries of the weight of `X_m` minus the
sum of those of `Y_m` at a place. The formulas compute it from the number of
height-one columns and the amount by which branching changes the columns.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

section Diagrams

open Finset

namespace New.Data

variable {P : Parameters} (D : Data P)

/-! ### The exponent of the branching map -/

/-- The number `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|μ|` is the sum of the entries of `μ`. -/
def branchExponent (τ : D.Φ) : ℤ :=
  branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ)

/-- The standard branching exponent takes the weights of `X_m` and `Y_m`. -/
lemma branchExponent_eq_branchingWeightSumDiff (τ : D.Φ) :
    D.branchExponent τ = branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ) :=
  rfl

/-- The first `n_j = D.n j` entries of `D.paramX τ` are twice the Harish-Chandra parameter of `X_j`
at `τ`. Their sum is twice `a_τ - (t + 1) (κ_1 + ⋯ + κ_j)`. -/
lemma sum_paramX (j : ℕ) (τ : D.Φ) :
    ∑ p ∈ range (D.n j), D.paramX τ p =
      2 * D.firstRowExcess τ - 2 * (D.t + 1) * ∑ i ∈ range j, (D.liftWeight (i + 1) τ : ℤ) := by
  induction j with
  | zero =>
    have h_head (p : ℕ) (hp : p ∈ range D.k) : D.paramX τ p =
        twiceBlockEntry D.k p + if p = 0 then 2 * (D.firstRowExcess τ : ℤ) else 0 :=
      ite_eq_left (mem_range.1 hp)
    simp [sum_congr rfl h_head, sum_add_distrib, sum_twiceBlockEntry, D.k_pos]
  | succ j ih =>
    have h_block : ∑ b ∈ range (D.t + 1), D.paramX τ (D.n j + b) =
        -2 * (D.t + 1) * D.liftWeight (j + 1) τ := by
      rw [sum_congr rfl fun b hb ↦ D.paramX_block j τ (mem_range.1 hb), sum_sub_distrib,
        sum_twiceBlockEntry, sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [n_succ, sum_range_add, ih, h_block, sum_range_succ]
    ring

/-- The first `n_m - 1` entries of `D.sortedParamY τ` are twice the Harish-Chandra parameter of the
definite space `Y_m` at the place `τ`, in decreasing order. For each `j`, the sum of the first
`n_j - 1` entries is twice `-(κ_{1/2} + ⋯ + κ_{j - 1/2}) - t (κ_1 + ⋯ + κ_j)`. The case `j = m` is
twice the sum of the entries of the parameter of `Y_m`. -/
lemma sum_sortedParamY (j : ℕ) (τ : D.Φ) :
    ∑ p ∈ range (D.n j - 1), D.sortedParamY τ p =
      -2 * ∑ i ∈ range j, (D.liftWeight (i + 1) τ - D.halfGap : ℤ) -
        2 * D.t * ∑ i ∈ range j, (D.liftWeight (i + 1) τ : ℤ) := by
  induction j with
  | zero =>
    have h_head (p : ℕ) (hp : p ∈ range (D.k - 1)) :
        D.sortedParamY τ p = twiceBlockEntry (D.k - 1) p := by
      have hp_lt : p + 1 < D.k := Nat.add_lt_of_lt_sub (mem_range.1 hp)
      rw [sortedParamY, doubledRowParameterAt, ite_eq_left hp_lt,
        D.two_mul_targetParameter_of_lt τ hp_lt]
    simp [sum_congr rfl h_head, sum_twiceBlockEntry]
  | succ j ih =>
    have h_rank : D.n (j + 1) - 1 = D.n j + D.t := by rw [n_succ, ← add_assoc, Nat.add_sub_cancel]
    have h_first : ∑ p ∈ range (D.n j), D.sortedParamY τ p =
        ∑ p ∈ range (D.n j - 1), D.sortedParamY τ p + D.sortedParamY τ (D.n j - 1) := by
      rw [← sum_range_succ, Nat.sub_add_cancel (D.n_pos j)]
    have h_block : ∑ b ∈ range D.t, D.sortedParamY τ (D.n j + b) =
        -2 * D.t * D.liftWeight (j + 1) τ := by
      rw [sum_congr rfl fun b hb ↦ D.sortedParamY_block j τ (mem_range.1 hb), sum_sub_distrib,
        sum_twiceBlockEntry, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [h_rank, sum_range_add, h_first, ih, sortedParamY_n_sub_one, targetParameter_sub_one_add,
      h_block, sum_range_succ, sum_range_succ]
    ring

/-- The exponent `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|μ|` is the sum of the entries of the
weight `μ`, equals `a_τ - m Δ / 2`. -/
lemma branchExponent_eq (τ : D.Φ) : D.branchExponent τ = D.firstRowExcess τ - D.m * D.halfGap := by
  -- The blocks have sum `0`, so `n_τ` is the difference of the sums of the parameters.
  have h_params : 2 * D.branchExponent τ = ∑ p ∈ range (D.n D.m), D.paramX τ p -
      ∑ p ∈ range (D.n D.m - 1), D.sortedParamY τ p := by
    simp only [branchExponent, branchingWeightSumDiff, mul_sub, mul_sum, two_mul_weightX, two_mul_weightY, sum_sub_distrib,
      sum_twiceBlockEntry, sub_zero]
  rw [sum_paramX, sum_sortedParamY, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    at h_params
  linarith

/-- Let `|μ|` be the sum of the entries of a weight `μ`. The exponent
`n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|` is the number of columns of `μ(X_m)` that lose a box under branching
to `Y_m`, plus the last entry of `μ(X_m)`. Of the `D.columnCount τ u` columns of height
`u < n_m = D.n D.m`, all but `D.keptColumns u` lose a box. This is the form of the exponent in
`New.exists_branching_matrix`. -/
lemma branchExponent_eq_sum_columns (τ : D.Φ) :
    D.branchExponent τ =
      (∑ u ∈ Ioo 0 (D.n D.m), (D.columnCount τ u - D.keptColumns u) : ℕ) + D.lastEntry D.m τ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, D.n D.m = N + 1 := Nat.exists_eq_add_one.2 (D.n_pos D.m)
  -- Pair entry `p` of `μ(Y_m)` with entry `p + 1` of `μ(X_m)`; entry `0` of `μ(X_m)` is left over.
  have h_pair : D.branchExponent τ =
      D.weightX D.m τ 0 - ∑ p ∈ range N, (D.keptColumns (p + 1) : ℤ) := by
    simp [branchExponent, branchingWeightSumDiff, hN, sum_range_succ', weightY_eq_weightX_add, sum_add_distrib]
  have h_shift : ∑ p ∈ range N, (D.keptColumns (p + 1) : ℤ) =
      ∑ u ∈ Ioo 0 (D.n D.m), (D.keptColumns u : ℤ) := by
    rw [hN, ← Ico_add_one_left_eq_Ioo, ← sum_Ico_add', range_eq_Ico]
  push_cast [h_pair, h_shift, D.weightX_eq D.m τ (D.n_pos D.m), D.keptColumns_le_columnCount τ,
    sum_sub_distrib]
  ring

/-- The sum of the exponents `n_τ` over the `f` infinite places of `E` is `#Φ_a · a - f m Δ / 2`,
where `Φ_a = D.aPlaces` is the set of `a`-places and `Δ / 2 = D.halfGap`. -/
lemma sum_branchExponent :
    (∑ τ : D.Φ, D.branchExponent τ : ℝ) = #D.aPlaces * D.a - D.f * (D.m * D.halfGap) := by
  simp [branchExponent_eq, firstRowExcess, sum_sub_distrib]

end New.Data

end Diagrams

end
