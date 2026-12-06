module

public import Foundations.LinearAlgebra.Speed
public import Representations.SchurModule.YoungDiagram.General.Blocks

/-!
# Weights and column counts in the lift tower

At a given place the weights are determined by the weight `κ` and half the gap.
The column counts also use the initial rank `k`, the block length `t` and the long-row excess.

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra SchurModule

@[expose] public section


namespace SchurModule

/-- The weight at the half-step numbered `i` is `κ + (i + 1) * halfGap`. -/
def shiftedWeightAt (κ halfGap i : ℕ) : ℕ := κ + (i + 1) * halfGap

/-- The weight of lift `j` is `κ + (2 * j + 1) * halfGap`. -/
def liftWeightAt (κ halfGap j : ℕ) : ℕ := shiftedWeightAt κ halfGap (2 * j)

/-- Entry `i` of the target parameter is `k / 2 - 1 - i` for `i + 1 < k`, and the
negative shifted weight at half-step `2 * (i + 1 - k) + 1` otherwise. -/
def targetParameterAt (k κ halfGap i : ℕ) : ℤ :=
  if i + 1 < k then k / 2 - 1 - i
  else -shiftedWeightAt κ halfGap (2 * (i + 1 - k) + 1)

/-- At height one the count of columns is `firstRowExcess`. At height `k ≠ 1` it is
`firstLiftWeight - (k + t + 1) / 2`. At higher stages `k + j * (t + 1)` it is `gap - (t + 1)`.
The count at all other heights is zero. -/
def columnCountAt (k t gap firstLiftWeight firstRowExcess h : ℕ) : ℕ :=
  if h = 1 then firstRowExcess
  else if h = k then firstLiftWeight - (k + t + 1) / 2
  else if k < h ∧ t + 1 ∣ h - k then gap - (t + 1) else 0

/-- The number of kept columns is `halfGap - (t + 1) / 2` at heights
`k + j * (t + 1)`, and zero at other heights. -/
def keptColumnsAt (k t halfGap h : ℕ) : ℕ :=
  if k ≤ h ∧ t + 1 ∣ h - k then halfGap - (t + 1) / 2 else 0

/-- The number of columns of height `h` after branching is `kept h + (columns (h + 1) -
kept (h + 1))`. -/
def branchingColumnsAt (columns kept : ℕ → ℕ) (h : ℕ) : ℕ :=
  kept h + (columns (h + 1) - kept (h + 1))

/-- On the tail of the target parameter, entry `i` is `halfGap - liftWeightAt κ halfGap (i + 2 - k)`. -/
lemma targetParameterAt_eq (k κ halfGap i : ℕ) :
    targetParameterAt k κ halfGap i =
      if i + 1 < k then (k / 2 - 1 - i : ℤ)
      else halfGap - liftWeightAt κ halfGap (i + 2 - k) := by
  rw [targetParameterAt]
  split_ifs with hi
  · rfl
  · have h_step : i + 2 - k = i + 1 - k + 1 := by omega
    rw [liftWeightAt, shiftedWeightAt, shiftedWeightAt, h_step]
    push_cast
    ring

/-- With the height-one count replaced by `a`, the number of columns is at most the contribution
`a` at height one, `firstLiftWeight` at height `k), and the gap. -/
lemma columnCountAt_le (k t gap firstLiftWeight firstRowExcess h a : ℕ) :
    (if h = 1 then a else columnCountAt k t gap firstLiftWeight firstRowExcess h) ≤
      (if h = 1 then a else 0) + (if h = k then firstLiftWeight else 0) + gap := by
  grind [columnCountAt]

/-- The last weight entry is `0` at stage zero and `previousRank / 2 - liftWeight`
at a positive stage. -/
def lastWeightEntryAt (j previousRank liftWeight : ℕ) : ℤ :=
  if j = 0 then 0 else (previousRank / 2 - liftWeight : ℤ)

/-- The doubled column parameter starts with the block `[k]` with first entry increased
by `2 * firstRowExcess`. Block `j + 1` after it has length `t + 1` and centre
`-liftWeight (j + 1)`. -/
def doubledColumnParameterAt (k t firstRowExcess : ℕ) (liftWeight : ℕ → ℕ) (p : ℕ) : ℤ :=
  if p < k then
    twiceBlockEntry k p + if p = 0 then 2 * (firstRowExcess : ℤ) else 0
  else
    twiceBlockEntry (t + 1) ((p - k) % (t + 1)) - 2 * liftWeight ((p - k) / (t + 1) + 1)

/-- The highest-weight entry is half the difference between the doubled parameter and the
corresponding entry of the doubled centred block of length `rank`. -/
def highestWeightEntry (rank p : ℕ) (doubledParameter : ℤ) : ℤ :=
  (doubledParameter - twiceBlockEntry rank p) / 2

/-- The diagram entry is `weight p + liftWeight - nextRank / 2` for `p < rank` and
zero elsewhere. -/
def liftDiagramAt (rank nextRank liftWeight : ℕ) (weight : ℕ → ℤ) (p : ℕ) : ℤ :=
  if p < rank then weight p + liftWeight - nextRank / 2 else 0

/-- The doubled row parameter lists the target entries interleaved with blocks of length
`t` whose centres are the negatives of the successive lift weights. -/
def doubledRowParameterAt (k t : ℕ) (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ)
    (p : ℕ) : ℤ :=
  if p + 1 < k then 2 * targetParameter p
  else if t + 1 ∣ p + 1 - k then
    2 * targetParameter (k - 1 + (p + 1 - k) / (t + 1))
  else
    twiceBlockEntry t ((p + 1 - k) % (t + 1) - 1) - 2 * liftWeight ((p + 1 - k) / (t + 1) + 1)

/-- At position `k + j * (t + 1) + b`, with `b < t + 1`, the doubled column parameter is
`twiceBlockEntry (t + 1) b - 2 * liftWeight (j + 1)`. -/
lemma doubledColumnParameterAt_block (k t firstRowExcess : ℕ) (liftWeight : ℕ → ℕ)
    (j : ℕ) {b : ℕ} (hb : b < t + 1) :
    doubledColumnParameterAt k t firstRowExcess liftWeight (k + j * (t + 1) + b) =
      twiceBlockEntry (t + 1) b - 2 * liftWeight (j + 1) := by
  have h_le : k ≤ k + j * (t + 1) + b := by omega
  have h_index : k + j * (t + 1) + b - k = b + (t + 1) * j := by
    rw [mul_comm j]
    omega
  have h_mod : (b + (t + 1) * j) % (t + 1) = b := by simp [Nat.mod_eq_of_lt hb]
  have h_div : (b + (t + 1) * j) / (t + 1) = j := by
    rw [Nat.add_mul_div_left _ _ t.succ_pos, Nat.div_eq_of_lt hb, zero_add]
  rw [doubledColumnParameterAt, ite_eq_right h_le.not_gt, h_index, h_mod, h_div]

/-- The long row contributes `a` at a place in the designated set and zero elsewhere. -/
def firstRowExcessAt {Φ : Type*} [DecidableEq Φ] (places : Finset Φ) (a : ℕ) (τ : Φ) : ℕ :=
  if τ ∈ places then a else 0

open Finset in
/-- The branching exponent is the sum of the column weight entries minus the sum
of the row weight entries, whose rank is one smaller. -/
def branchingWeightSumDiff (rank : ℕ) (columnWeight rowWeight : ℕ → ℤ) : ℤ :=
  (∑ p ∈ range rank, columnWeight p) - ∑ p ∈ range (rank - 1), rowWeight p

end SchurModule
