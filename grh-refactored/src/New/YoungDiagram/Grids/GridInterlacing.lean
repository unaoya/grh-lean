module

public import New.Setting.Sizes.Weights
public import New.YoungDiagram.Grids.GridNodes
public import Representations.DiscreteSeries.YoungDiagram.General.Arithmetic

/-!
# Interlacing at the diagonal grid nodes

`gridParam_interlace` compares the doubled parameters of `Y` and `Ỹ` at
`(m, m)`. The comparison counts the base entries and the
added blocks above a given bound. The cardinality estimate for any node with
`i, j ≤ m` also follows from the lengths of those blocks.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace DiscreteSeries

open Fintype Finset

/-- The extra base point in grid `Ỹ` makes the odd base rank even. The two families of
blocks in that grid have even length, and both families in grid `Y` have odd length.
This is the component form of `New.Data.card_gridIndex_mod_two`. -/
lemma card_gridNodeIndex_mod_two {I : Type} [Fintype I] {t : ℕ}
    (h_base : Odd (card I)) (h_t : Odd t) (z : Bool) (i j : ℕ) :
    card (GridNodeIndex I t z i j) % 2 = if z then 0 else (i + j + 1) % 2 := by
  rw [card_gridNodeIndex]
  induction i with
  | zero => induction j <;> grind
  | succ i ih => grind

/-- Without an offset, every sign is positive once the column index reaches the last
possibly negative base entry. -/
lemma gridSignsAt_eq_one {I : Type} {r k t i j : ℕ}
    (number : I ≃ Fin r) (z : Bool) (h_rank : r + z.toNat ≤ k + j) :
    gridSignsAt number k t 0 z i j = 1 := by
  funext x
  simp only [gridSignsAt, gridSignsOnBlocks]
  rcases gridBlockEquivAt number t z i j x with (⟨n, hn⟩ | y) | y
  · have h_le : n + 1 - k ≤ j := by grind [Bool]
    simp [New.Data.entrySign_eq_neg_one_pow, h_le, ← two_mul]
  all_goals rfl

/-- The initial base entries alternate up to the next entry of the target parameter.
This is the component form of `New.Data.sum_ite_targetParameter_sub_sum_ite_mem_Icc`. -/
private lemma diagonalInterlacing_base {k weight halfGap t : ℕ}
    (h_pos : 0 < k) (h_even : Even k) (h_gap : k + t + 1 ≤ halfGap) (x : ℤ) :
    ∑ n ∈ range (k - 1 + 1), (if x < -(2 * targetParameterAt k weight halfGap n) - 1 then 1 else 0 : ℤ) -
        ∑ n ∈ range (k - 1), (if x < 2 * targetParameterAt k weight halfGap n then 1 else 0 : ℤ) ∈
      Icc (if x < 2 * targetParameterAt k weight halfGap (k - 1) then 1 else 0 : ℤ)
        (if x < -(2 * targetParameterAt k weight halfGap (k - 1)) - 1 then 1 else 0) := by
  -- The first `k - 1` entries of twice the target parameter form the block `k - 2, k - 4, …`.
  have h_k : k % 2 = 0 := Nat.even_iff.1 h_even
  have h_falling (n : Fin (k - 1)) : 2 * targetParameterAt k weight halfGap n = k - 2 - 2 * n := by
    rw [targetParameterAt_eq, ite_eq_left (by omega)]
    omega
  have h_rising (n : Fin (k - 1)) : -(k - 2 - 2 * n : ℤ) - 1 = 1 - k + 2 * n := by ring
  -- The next entry lies far below this block.
  have h_next : targetParameterAt k weight halfGap (k - 1) = halfGap - liftWeightAt weight halfGap 1 :=
    by
      simpa only [Nat.add_zero, Nat.zero_add] using
        targetParameterAt_sub_one_add k weight halfGap 0 h_pos
  have h_centre : 2 * halfGap ≤ liftWeightAt weight halfGap 1 := by
    simp [liftWeightAt, shiftedWeightAt]
    omega
  rw [sum_range_succ, sum_range, sum_range, mem_Icc]
  simp only [h_falling, h_rising, New.Data.sum_ite_lt_sub_two_mul, New.Data.sum_ite_lt_add_two_mul, h_next]
  omega

/-- The doubled entries at the diagonal node alternate between the two grids. Counting
entries above `x`, the conjugate grid has either the same count or one extra entry. -/
lemma gridParameterOnBlocks_diagonal_interlace
    {k weight halfGap t : ℕ} (h_pos : 0 < k) (h_even : Even k)
    (h_t : 0 < t) (h_gap : k + t + 1 ≤ halfGap) (m : ℕ) (x : ℤ) :
    let r := k - 1 + m
    (#{y : (Fin (r + 1) ⊕ Fin m × Fin (t + 1)) ⊕ Fin m × Fin (t - 1) |
        x < -gridParameterOnBlocks t 0 true (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap) y} -
      #{y : (Fin r ⊕ Fin m × Fin t) ⊕ Fin m × Fin t |
        x < gridParameterOnBlocks t 0 false (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap) y} : ℤ) ∈ Icc 0 1 := by
  let r := k - 1 + m
  dsimp only
  let φ (y : ℤ) : ℤ := if x < y then 1 else 0
  -- `g n y` is `⌊(y - x) / 2⌋` clamped to the interval `[0, n]`
  let g (n y : ℤ) : ℤ := max 0 (min n ((y - x) / 2))
  -- the counts over the blocks `A, A - 2, …` and `A, A + 2, …` of length `n`
  have h_falling (A : ℤ) (n : ℕ) : ∑ b : Fin n, φ (A - 2 * b) = g n (A + 1) :=
    New.Data.sum_ite_lt_sub_two_mul x A n
  have h_rising (A : ℤ) (n : ℕ) : ∑ b : Fin n, φ (A + 2 * b) = g n (A + 2 * n - 1) :=
    New.Data.sum_ite_lt_add_two_mul x A n
  -- the counts on `Y^m_m` and on `Ỹ^m_m`, for a base of `Y` with `r` entries
  let countY (r m : ℕ) : ℤ := ∑ n ∈ range r, φ (2 * targetParameterAt k weight halfGap n) +
    ∑ l ∈ range m, g t (2 * liftWeightAt weight halfGap (l + 1) + t) + ∑ l ∈ range m,
      g t (-2 * liftWeightAt weight halfGap (l + 1) + t)
  let countYTilde (r m : ℕ) : ℤ := ∑ n ∈ range (r + 1), φ (-(2 * targetParameterAt k weight halfGap n) - 1) +
    ∑ l ∈ range m, g (t + 1) (-2 * liftWeightAt weight halfGap (l + 1) + t + 1) +
    ∑ l ∈ range m, g (t - 1) (2 * liftWeightAt weight halfGap (l + 1) + t - 1)
  have h_bound (m : ℕ) : countYTilde (k - 1 + m) m - countY (k - 1 + m) m ∈
      Icc (φ (2 * targetParameterAt k weight halfGap (k - 1 + m)))
        (φ (-(2 * targetParameterAt k weight halfGap (k - 1 + m)) - 1)) := by
    induction m with
    | zero => simpa [countY, countYTilde, φ] using diagonalInterlacing_base h_pos h_even h_gap x
    | succ m ih =>
      -- The down blocks at `-w_(m+1)` lie between the entries `k - 1 + m` and `k + m` of the target
      -- parameter, and the up blocks at `w_(m+1)` between their negatives.
      have h_succ : liftWeightAt weight halfGap (m + 1 + 1) =
          liftWeightAt weight halfGap (m + 1) + 2 * halfGap := by
        simp only [liftWeightAt, shiftedWeightAt]
        ring
      have h_down :
          g (t + 1) (-2 * liftWeightAt weight halfGap (m + 1) + t + 1) - g t
            (-2 * liftWeightAt weight halfGap (m + 1) + t) ∈
            Icc (φ (2 * targetParameterAt k weight halfGap (k - 1 + (m + 1))))
              (φ (2 * targetParameterAt k weight halfGap (k - 1 + m))) := by
        simp only [targetParameterAt_sub_one_add _ _ _ _ h_pos]
        exact New.Data.max_min_succ_sub_max_min_mem_Icc x (by omega) (by omega) (by omega)
      have h_up : g t (2 * liftWeightAt weight halfGap (m + 1) + t) - g (t - 1)
        (2 * liftWeightAt weight halfGap (m + 1) + t - 1) ∈
          Icc (φ (-(2 * targetParameterAt k weight halfGap (k - 1 + m)) - 1))
            (φ (-(2 * targetParameterAt k weight halfGap (k - 1 + (m + 1))) - 1)) := by
        simp only [targetParameterAt_sub_one_add _ _ _ _ h_pos]
        simpa only [sub_add_cancel, ← add_sub_assoc] using
          New.Data.max_min_succ_sub_max_min_mem_Icc x (n := t - 1)
            (c := 2 * liftWeightAt weight halfGap (m + 1))
            (by omega) (by omega) (by omega)
      simp only [countY, countYTilde, ← add_assoc, sum_range_succ, mem_Icc] at ih h_down h_up ⊢
      omega
  have h_false : ∑ y : (Fin r ⊕ Fin m × Fin t) ⊕ Fin m × Fin t,
      φ (gridParameterOnBlocks t 0 false (targetParameterAt k weight halfGap)
        (liftWeightAt weight halfGap) y) = countY r m := by
    simp [gridParameterOnBlocks_false, countY, ← two_mul m, sum_prod_type, sum_range, h_falling]
  have h_neg (y : (Fin (r + 1) ⊕ Fin m × Fin (t + 1)) ⊕ Fin m × Fin (t - 1)) :
      -gridParameterOnBlocks t 0 true (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap) y =
        y.elim (Sum.elim
          (fun n ↦ -(2 * targetParameterAt k weight halfGap n.val) - 1)
          (fun (l, b) ↦ (-2 * liftWeightAt weight halfGap (l + 1) - (t + 1) + 1 + 2 * b : ℤ)))
          (fun (l, b) ↦ (2 * liftWeightAt weight halfGap (l + 1) - (t - 1) + 1 + 2 * b : ℤ)) := by
    rw [gridParameterOnBlocks_true]
    rcases y with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> simp <;> ring
  have h_true : ∑ y : (Fin (r + 1) ⊕ Fin m × Fin (t + 1)) ⊕ Fin m × Fin (t - 1),
      φ (-gridParameterOnBlocks t 0 true (targetParameterAt k weight halfGap)
        (liftWeightAt weight halfGap) y) = countYTilde r m := by
    simp only [countYTilde, h_neg, sum_sum_type, sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      h_rising, sum_range, Nat.cast_pred h_t, Nat.cast_succ]
    ring_nf
  have h_counts : countYTilde r m - countY r m ∈ Icc 0 1 :=
    Icc_subset_Icc (ite_nonneg zero_le_one le_rfl) (ite_le_one le_rfl zero_le_one) (h_bound m)
  simp only [φ, r] at h_true h_false
  push_cast [card_filter]
  rw [h_true, h_false]
  exact h_counts

end DiscreteSeries

namespace SchurModule

/-- An increase of `c` in the lift index contributes at least `c` full gaps. -/
lemma liftWeightAt_add_mul_gap_le (weight halfGap : ℕ) {a b c : ℕ} (h : a + c ≤ b) :
    liftWeightAt weight halfGap a + c * (2 * halfGap) ≤ liftWeightAt weight halfGap b := by
  have h_eq : liftWeightAt weight halfGap a + c * (2 * halfGap) =
      liftWeightAt weight halfGap (a + c) := by
    simp only [liftWeightAt, shiftedWeightAt]
    ring
  rw [h_eq]
  simp only [liftWeightAt, shiftedWeightAt]
  gcongr

/-- Distinct lift indices give a full gap, or two when separated by an intermediate index.
This is the component form of `New.Data.liftWeight_add_gap_le`. -/
lemma liftWeightAt_add_gap_le (weight halfGap a b : ℕ) (hab : a < b) :
    liftWeightAt weight halfGap a + (if a + 1 < b then 2 else 1) * (2 * halfGap) ≤
      liftWeightAt weight halfGap b := by
  apply liftWeightAt_add_mul_gap_le
  split_ifs <;> omega

end SchurModule

namespace DiscreteSeries

open Fintype Finset

/-- Interlacing on the diagonal of the two grids after numbering the initial
row basis. -/
lemma gridParamAt_diagonal_interlace
    {I : Type} [Fintype I] {k t m r : ℕ} (number : I ≃ Fin r)
    (h_rank : r = k - 1 + m) (h_k : 0 < k) (h_even : Even k) (h_t : 0 < t)
    {halfGap : ℕ} (h_gap : k + t + 1 ≤ halfGap) (weight : ℕ) (x : ℤ) :
    (#{y' : GridNodeIndex I t true m m |
          x < -gridParamAt number t 0 true m m (targetParameterAt k weight halfGap)
            (liftWeightAt weight halfGap) y'} -
      #{y : GridNodeIndex I t false m m |
          x < gridParamAt number t 0 false m m (targetParameterAt k weight halfGap)
            (liftWeightAt weight halfGap) y} : ℤ) ∈ Icc 0 1 := by
  have h_card (flag : Bool) : Fintype.card {y : GridNodeIndex I t flag m m //
      if flag then
        x < -gridParamAt number t 0 flag m m (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap) y
      else
        x < gridParamAt number t 0 flag m m (targetParameterAt k weight halfGap)
          (liftWeightAt weight halfGap) y} =
      Fintype.card {y : (Fin (r + flag.toNat) ⊕ Fin m × Fin (t + flag.toNat)) ⊕
          Fin m × Fin (t - flag.toNat) //
        if flag then
          x < -gridParameterOnBlocks t 0 flag (targetParameterAt k weight halfGap)
            (liftWeightAt weight halfGap) y
        else
          x < gridParameterOnBlocks t 0 flag (targetParameterAt k weight halfGap)
            (liftWeightAt weight halfGap) y} :=
    Fintype.card_congr (Equiv.subtypeEquiv (gridBlockEquivAt number t flag m m) fun _ ↦ Iff.rfl)
  have h_true := h_card true
  have h_false := h_card false
  simp [Fintype.card_subtype] at h_true h_false
  rw [h_true, h_false, h_rank]
  exact gridParameterOnBlocks_diagonal_interlace (weight := weight) h_k h_even h_t h_gap m x

/-- The absolute values of the entries at a grid node are bounded by ten times
the top lift weight. -/
lemma abs_gridParamAt_le_ten_mul_liftWeightAt
    {I : Type} {k t m r i j : ℕ} (number : I ≃ Fin r) (z : Bool)
    (h_rank : r + 1 = k + m) (h_k : 0 < k) (hm : 0 < m) (weight halfGap : ℕ)
    (h_gap : k + t + 1 ≤ halfGap)
    (hi : i ≤ m) (hj : j ≤ m) (x : GridNodeIndex I t z i j) :
    |gridParamAt number t 0 z i j (targetParameterAt k weight halfGap)
      (liftWeightAt weight halfGap) x| ≤ (10 * liftWeightAt weight halfGap (2 * m) : ℕ) := by
  have h_mono (a : ℕ) (ha : a ≤ 2 * m) :
      liftWeightAt weight halfGap a ≤ liftWeightAt weight halfGap (2 * m) := by
    simpa only [zero_mul, add_zero] using
      liftWeightAt_add_mul_gap_le weight halfGap (c := 0) (by simpa only [add_zero] using ha)
  have h_half : halfGap ≤ liftWeightAt weight halfGap (2 * m) := by
    simp only [liftWeightAt, shiftedWeightAt]
    exact (Nat.le_mul_of_pos_left halfGap (by omega)).trans (Nat.le_add_left _ _)
  have h_size := h_gap.trans h_half
  simp only [gridParamAt, gridParameterOnBlocks]
  rcases gridBlockEquivAt number t z i j x with (n | ⟨l, b⟩) | ⟨l, b⟩
  · simp only [Sum.elim_inl]
    have h_le := h_mono (n + 2 - k) (by have := n.isLt; cases z <;> simp at * <;> omega)
    grind [targetParameterAt_eq]
  · have h_le := h_mono (l + 1) (by omega)
    simp only [Sum.elim_inl, Sum.elim_inr]
    grind
  · have h_le := h_mono (l + 1) (by omega)
    simp only [Sum.elim_inr]
    grind

/-- With at most `m` blocks in both directions, a grid node has at most
twice the column rank at stage `m`. -/
lemma card_gridNodeIndex_le_two_mul_columnStageRank
    {I : Type} [Fintype I] {k t m i j : ℕ} (z : Bool)
    (h_rank : card I + 1 = k + m) (hi : i ≤ m) (hj : j ≤ m) :
    card (GridNodeIndex I t z i j) ≤ 2 * columnStageRank k t m :=
  calc
    _ = card I + z.toNat + i * (t + z.toNat) + j * (t - z.toNat) := card_gridNodeIndex t z i j
    _ ≤ card I + z.toNat + m * (t + z.toNat) + m * (t - z.toNat) := by gcongr
    _ ≤ 2 * columnStageRank k t m := by
      have hz : z.toNat ≤ 1 := by cases z <;> decide
      have h_up := Nat.mul_le_mul_left m (Nat.add_le_add_left hz t)
      have h_down := Nat.mul_le_mul_left m (Nat.sub_le t z.toNat)
      simp only [columnStageRank, Nat.mul_add, Nat.mul_one] at h_up ⊢
      omega

/-- The grid node has an index whenever its base has one. -/
lemma nonempty_gridNodeIndex_of_nonempty {I : Type} [Fintype I] (hI : Nonempty I)
    (t : ℕ) (z : Bool) (i j : ℕ) : Nonempty (GridNodeIndex I t z i j) := by
  have h_card : 0 < card I := card_pos_iff.2 hI
  rw [← card_pos_iff, card_gridNodeIndex]
  omega

end DiscreteSeries

/-! ## Standard data -/

namespace New.Data

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

/-! ### Gaps, interlacing and sizes of the parameters -/

/-- For `m ≤ j` and offset `0`, all signs at the node `(i, j)` are `+1`. -/
lemma gridSigns_eq_one (hj : D.m ≤ j) : D.gridSigns z 0 i j = 1 := by
  have h_rank : D.r + z.toNat ≤ D.k + j := by grind [D.r_add_one, Bool]
  exact gridSignsAt_eq_one D.basisNumber z h_rank

/-- At the infinite place `τ` and with offset `0`, the entries of the parameters of the node
`(m, m)` of grid `Ỹ` (doubled, these are `-gridParam true`) and of grid `Y` (flag `false`)
alternate in decreasing order, the
first coming from `Ỹ`: for every integer `x`, the number of doubled entries above `x` on `Ỹ^m_m`,
less that on `Y^m_m`, is `0` or `1`. -/
lemma gridParam_interlace (x : ℤ) :
    (#{y' : D.GridIndex true D.m D.m | x < -D.gridParam true 0 D.m D.m τ y'} -
      #{y : D.GridIndex false D.m D.m | x < D.gridParam false 0 D.m D.m τ y} : ℤ) ∈ Icc 0 1 := by
  have h_rank : D.r = D.k - 1 + D.m := by grind [D.r_add_one, D.k_pos]
  exact gridParamAt_diagonal_interlace D.basisNumber h_rank
    D.k_pos D.k_even D.t_odd.pos D.k_add_t_add_one_le_halfGap (D.weight τ) x

/-- For `i, j ≤ m` and offset `0`, all entries of the doubled parameter at the node `(i, j)` have
absolute value at most `⌈20 b⌉`, where `b = D.b = exp D.logB`. -/
lemma abs_gridParam_le (hi : i ≤ D.m) (hj : j ≤ D.m) (x : D.GridIndex z i j) :
    |D.gridParam z 0 i j τ x| ≤ ⌈20 * D.b⌉₊ := by
  have h_top : 10 * D.liftWeight (2 * D.m) τ ≤ ⌈20 * D.b⌉₊ := by
    rify
    linarith [D.liftWeight_le_two_mul_b (le_refl (2 * D.m)) τ, Nat.le_ceil (20 * D.b)]
  have hm : 0 < D.m := (by decide : 0 < 10000).trans_le D.ten_thousand_le_m
  have h := abs_gridParamAt_le_ten_mul_liftWeightAt D.basisNumber z D.r_add_one
    D.k_pos hm (D.weight τ) D.halfGap D.k_add_t_add_one_le_halfGap hi hj x
  exact h.trans (by exact_mod_cast h_top)

/-- For `i, j ≤ m`, the node `(i, j)` of either grid has rank at most `2 * D.n m`, where
`D.n m = k + m (t + 1)`. -/
lemma card_gridIndex_le (hi : i ≤ D.m) (hj : j ≤ D.m) :
    Fintype.card (D.GridIndex z i j) ≤ 2 * D.n D.m :=
  calc
    _ = card (GridNodeIndex D.RowIndex D.t z i j) :=
      Fintype.card_congr (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j))
    _ ≤ 2 * D.n D.m :=
      card_gridNodeIndex_le_two_mul_columnStageRank z
        (by simpa only [D.card_rowIndex] using D.r_add_one) hi hj

instance : Nonempty (D.GridIndex z i j) :=
  Nonempty.map (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j)).symm
    (nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty D.RowIndex) D.t z i j)

end Nodes

end New.Data

end
