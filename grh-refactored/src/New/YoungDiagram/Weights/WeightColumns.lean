module

public import New.NumberTheory.Twists.TameCharacters
public import New.YoungDiagram.General.TowerWeights

/-!
# Columns of the definite weights

For the lift from `X_j` to `X_{j+1}`, `columnCount τ h` gives the number of
columns of height `h` below the rank of `X_{j+1}`. The counts can be nonzero
at height one and at the ranks in the chain. For branching from `X_m` to
`Y_m`, `keptColumns h` counts the columns that keep their height. The other
columns lose one box.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Finset

variable {P : Parameters} (D : Data P)

/-- The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j`
of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`. For
`h = 1` it is `D.a` at the places in `D.aPlaces` and `0` elsewhere; for `h = k ≠ 1` it is
`κ_1(τ) − ⌊(k + t + 1) / 2⌋`, with `κ_1(τ) = D.liftWeight 1 τ`; for `h > k` with `h ≡ k` mod `t + 1`
it is the gap `D.gap` minus `t + 1`; else it is `0`. Subtraction is that of natural numbers. -/
def columnCount (τ : D.Φ) (h : ℕ) : ℕ :=
  if h = 1 then
    (if τ ∈ D.aPlaces then D.a else 0)
  else if h = D.k then
    D.liftWeight 1 τ - (D.k + D.t + 1) / 2
  else if D.k < h ∧ D.t + 1 ∣ h - D.k then D.gap - (D.t + 1) else 0

/-- Bound on the number of columns of height `h` at `τ`, with the count at height one replaced by
`a`: `D.columnCount τ h` (or `a` if `h = 1`) is at most `a` (if `h = 1`) plus `D.liftWeight 1 τ` (if
`h = D.k`) plus the gap `D.gap`. -/
lemma columnCount_le (τ : D.Φ) (h a : ℕ) :
    (if h = 1 then a else D.columnCount τ h) ≤
      (if h = 1 then a else 0) + (if h = D.k then D.liftWeight 1 τ else 0) + D.gap :=
  columnCountAt_le D.k D.t D.gap (D.liftWeight 1 τ) (if τ ∈ D.aPlaces then D.a else 0) h a

/-- Let `m = D.m` be the number of lifts, and let `X_m`, `Y_m` be the definite spaces of ranks `n_m`
and `n_m - 1`. For `h < n_m` this is the number of columns of height `h` of the weight on `X_m` that
keep their height under branching to `Y_m` (see `weightY_eq`). It is `Δ / 2 − (t + 1) / 2`, with
`Δ / 2 = D.halfGap` half the gap, if `h ≥ k` and `h ≡ k` mod `t + 1`, and `0` otherwise. -/
def keptColumns (h : ℕ) : ℕ := if D.k ≤ h ∧ D.t + 1 ∣ h - D.k then D.reducedHalfGap else 0

/-- The standard kept column count of height `h` is `keptColumnsAt D.k D.t D.halfGap h`. -/
lemma keptColumns_eq_keptColumnsAt (h : ℕ) :
    D.keptColumns h = keptColumnsAt D.k D.t D.halfGap h :=
  rfl

/-- The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see
`weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on
`X_m` that are not kept. -/
def columnsY (τ : D.Φ) (h : ℕ) : ℕ :=
  branchingColumnsAt (D.columnCount τ) D.keptColumns h

/-- The standard column count on `Y_m` comes from branching the columns on `X_m`. -/
lemma columnsY_eq_branchingColumnsAt (τ : D.Φ) (h : ℕ) :
    D.columnsY τ h = branchingColumnsAt (D.columnCount τ) D.keptColumns h :=
  rfl

lemma n_succ (j : ℕ) : D.n (j + 1) = D.n j + (D.t + 1) := by grind [n]

lemma k_le_n (j : ℕ) : D.k ≤ D.n j := by simp [n]

lemma n_pos (j : ℕ) : 0 < D.n j := D.k_pos.trans_le (D.k_le_n j)

/-- Each rank `n_j = k + j (t + 1)` is even, as `k` is even and `t` is odd. -/
lemma n_even (j : ℕ) : Even (D.n j) := D.k_even.add (D.t_odd.add_one.mul_left j)

lemma halfGap_le_liftWeight (j : ℕ) (τ : D.Φ) :
    D.halfGap ≤ D.liftWeight j τ := by simp [liftWeight_eq]

/-- The number `a_τ`: it is `a` at the places in `D.aPlaces` (the `a`-places) and `0` elsewhere. -/
def firstRowExcess (τ : D.Φ) : ℕ := if τ ∈ D.aPlaces then D.a else 0

/-- The long-row length uses `D.aPlaces` and `D.a`. -/
lemma firstRowExcess_eq_firstRowExcessAt (τ : D.Φ) :
    D.firstRowExcess τ = firstRowExcessAt D.aPlaces D.a τ :=
  rfl

/-- The standard number of columns of height `h` has first lift weight `D.liftWeight 1 τ`
and long-row excess `D.firstRowExcess τ` in the general formula. -/
lemma columnCount_eq_columnCountAt (τ : D.Φ) (h : ℕ) :
    D.columnCount τ h =
      columnCountAt D.k D.t D.gap (D.liftWeight 1 τ) (D.firstRowExcess τ) h :=
  rfl

lemma columnCount_one (τ : D.Φ) : D.columnCount τ 1 = D.firstRowExcess τ := by
  simp [columnCount, firstRowExcess]

lemma one_lt_k : 1 < D.k := by grind [D.ten_thousand_le_m, D.hundred_mul_m_le_k]

/-- There are `κ_1 - n_1 / 2` columns of height `k`; this number is not negative. -/
lemma cast_columnCount_k (τ : D.Φ) : (D.columnCount τ D.k : ℤ) = D.liftWeight 1 τ - D.n 1 / 2 := by
  have h_le : D.k + D.t + 1 ≤ D.liftWeight 1 τ :=
    D.k_add_t_add_one_le_halfGap.trans (D.halfGap_le_liftWeight 1 τ)
  rw [columnCount, ite_eq_right D.one_lt_k.ne', ite_eq_left rfl, n_succ, n_apply_zero]
  omega

/-- There are `Δ - t - 1` columns of height `n_{j+1}`; this number is not negative. -/
lemma cast_columnCount_n_succ (j : ℕ) (τ : D.Φ) :
    (D.columnCount τ (D.n (j + 1)) : ℤ) = D.gap - (D.t + 1) := by
  have h_le : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_lt : D.k < D.n (j + 1) := by grind [n_succ, D.k_le_n j]
  have h_dvd : D.t + 1 ∣ D.n (j + 1) - D.k := by simp [n]
  rw [columnCount, ite_eq_right (D.one_lt_k.trans h_lt).ne', ite_eq_right h_lt.ne',
    ite_eq_left ⟨h_lt, h_dvd⟩, Data.gap]
  omega

/-- No column has a height below `k` other than `1`. -/
lemma columnCount_eq_zero_of_lt_k (τ : D.Φ) {u : ℕ} (h_one : u ≠ 1) (hu : u < D.k) :
    D.columnCount τ u = 0 := by
  simp [columnCount, h_one, hu.ne, hu.not_gt]

/-- A height `u` strictly between `n_j` and `n_{j+1}` is none of the ranks `n_i`: the step
`t + 1` of the ranks does not divide `u - k`. -/
lemma not_dvd_sub_k (j : ℕ) {u : ℕ} (hu : u ∈ Ioo (D.n j) (D.n (j + 1))) : ¬D.t + 1 ∣ u - D.k := by
  rw [mem_Ioo, Data.n_apply, Data.n_apply, mul_comm j, mul_comm (j + 1)] at hu
  exact Nat.not_dvd_of_lt_of_lt_mul_succ (k := j) (by omega) (by omega)

/-- No column has a height strictly between the ranks `n_j` and `n_{j+1}`. -/
lemma columnCount_eq_zero_of_mem_Ioo (j : ℕ) (τ : D.Φ) {u : ℕ}
    (hu : u ∈ Ioo (D.n j) (D.n (j + 1))) :
    D.columnCount τ u = 0 := by
  have h_lt : D.k < u := (D.k_le_n j).trans_lt (mem_Ioo.1 hu).1
  simp [columnCount, (D.one_lt_k.trans h_lt).ne', h_lt.ne', D.not_dvd_sub_k j hu]

/-- The number of columns of height strictly between `p` and `k` is `a_τ = D.firstRowExcess τ` for
`p = 0` and `0` otherwise, as only the height `1` occurs below `k`. -/
lemma cast_sum_columnCount_Ioo_k (τ : D.Φ) {p : ℕ} :
    ((∑ u ∈ Ioo p D.k, D.columnCount τ u : ℕ) : ℤ) =
      if p = 0 then (D.firstRowExcess τ : ℤ) else 0 := by
  rw [sum_eq_ite 1 fun u hu h_one ↦ D.columnCount_eq_zero_of_lt_k τ h_one (mem_Ioo.1 hu).2]
  simp [columnCount_one, D.one_lt_k]

/-- For `p < n_j`, the columns of height strictly between `p` and `n_{j+1}` are those of height
strictly between `p` and `n_j` and those of height `n_j`. -/
lemma sum_columnCount_Ioo_succ (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n j) :
    ∑ u ∈ Ioo p (D.n (j + 1)), D.columnCount τ u =
      ∑ u ∈ Ioo p (D.n j), D.columnCount τ u + D.columnCount τ (D.n j) := by
  have h_subset : Ioc p (D.n j) ⊆ Ioo p (D.n (j + 1)) := Ioc_subset_Ioo_right (by simp [n_succ])
  have h_zero : ∀ u ∈ Ioo p (D.n (j + 1)), u ∉ Ioc p (D.n j) → D.columnCount τ u = 0 :=
    fun u hu hu_not_mem ↦ D.columnCount_eq_zero_of_mem_Ioo j τ (by grind)
  rw [sum_Ioo_add_eq_sum_Ioc hp, sum_subset h_subset h_zero]

end New.Data

end
