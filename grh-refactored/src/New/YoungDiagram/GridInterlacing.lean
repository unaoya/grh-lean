module

public import New.YoungDiagram.GridNodes

/-!
# Interlacing at the diagonal grid nodes

`gridParam_interlace` compares the doubled parameters of `Y` and `Ỹ` at
`(m, m)`. The comparison counts the base entries and the
added blocks above a given bound. The cardinality estimate for any node with
`i, j ≤ m` also follows from the lengths of those blocks.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

/-! ### Gaps, interlacing and sizes of the parameters -/

/-- The parity of the size of the index set `D.GridIndex z i j` of the node `(i, j)`: it is even in
grid `Ỹ` (`z = true`), and in grid `Y` (`z = false`) it is odd iff `i + j` is even. -/
lemma card_gridIndex_mod_two (z : Bool) (i j : ℕ) :
    Fintype.card (D.GridIndex z i j) % 2 = (if z then 0 else (i + j + 1) % 2) := by
  -- each added block has odd length in grid `Y` and even length in grid `Ỹ`
  rw [card_gridIndex]
  induction i with
  | zero => induction j <;> grind [D.r_odd, D.t_odd]
  | succ i ih => grind [D.t_odd]

/-- If the index increases by at least `c`, the weight increases by at least `c * D.gap`. -/
lemma liftWeight_add_mul_gap_le {a b c : ℕ} (h : a + c ≤ b) :
    D.liftWeight a τ + c * D.gap ≤ D.liftWeight b τ := by
  rw [← D.liftWeight_add a τ c]
  simp only [D.liftWeight_eq]
  gcongr

/-- The weights `D.liftWeight a τ` increase by at least `D.gap` from `a` to any `b > a`, and by at
least `2 * D.gap` if `b > a + 1`. -/
lemma liftWeight_add_gap_le (a b : ℕ) (hab : a < b) :
    D.liftWeight a τ + (if a + 1 < b then 2 else 1) * D.gap ≤ D.liftWeight b τ := by
  apply D.liftWeight_add_mul_gap_le τ
  split_ifs <;> omega

local grind_pattern liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-- For `m ≤ j` and offset `0`, all signs at the node `(i, j)` are `+1`. -/
lemma gridSigns_eq_one (hj : D.m ≤ j) : D.gridSigns z 0 i j = 1 := by
  funext x
  rw [gridSigns]
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | y) | y
  · -- here `n + 1 - k ≤ m ≤ j`, so the exponent of `-1` is `2 (n + 1 - k)`
    have h_le : n + 1 - D.k ≤ j := by grind [Bool]
    simp [entrySign_eq_neg_one_pow, h_le, ← two_mul]
  all_goals rfl

/-- The number of entries above `x` of the falling block `A, A - 2, …` of length `n` is
`⌊(A + 1 - x) / 2⌋`, clamped to the interval `[0, n]`. -/
lemma sum_ite_lt_sub_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A - 2 * b then 1 else 0 : ℤ) = max 0 (min (n : ℤ) ((A + 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- The number of entries above `x` of the rising block `A, A + 2, …` of length `n` is
`⌊(A + 2 n - 1 - x) / 2⌋`, clamped to the interval `[0, n]`. -/
lemma sum_ite_lt_add_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A + 2 * b then 1 else 0 : ℤ) =
      max 0 (min (n : ℤ) ((A + 2 * n - 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- Two blocks with step `2` and the same centre `c`, of lengths `n + 1` and `n`, interlace. The
left side is the number of entries above `x` of the longer block, less that of the shorter one. It
is `1` if `x` is below an integer `low ≤ c - n`, it is `0` if `x` is not below an integer
`high ≥ c + n`, and it is always `0` or `1`. -/
lemma max_min_succ_sub_max_min_mem_Icc (x : ℤ) {n c low high : ℤ} (hn : 0 ≤ n)
    (h_low : low ≤ c - n) (h_high : c + n ≤ high) :
    max 0 (min (n + 1) ((c + n + 1 - x) / 2)) - max 0 (min n ((c + n - x) / 2)) ∈
      Icc (if x < low then 1 else 0 : ℤ) (if x < high then 1 else 0) := by
  grind

/-- The base case of `gridParam_interlace`. Let `λ_n = D.targetParameter τ n` be the entries of the
target parameter and `s = 2 λ_(k-1)`. The number of `n < k` with `x < -2 λ_n - 1`, less the number
of `n < k - 1` with `x < 2 λ_n`, is `1` if `x < s`, is `0` if `-s - 1 ≤ x`, and is always `0` or
`1`. -/
lemma sum_ite_targetParameter_sub_sum_ite_mem_Icc (x : ℤ) :
    ∑ n ∈ range (D.k - 1 + 1), (if x < -(2 * D.targetParameter τ n) - 1 then 1 else 0 : ℤ) -
        ∑ n ∈ range (D.k - 1), (if x < 2 * D.targetParameter τ n then 1 else 0 : ℤ) ∈
      Icc (if x < 2 * D.targetParameter τ (D.k - 1) then 1 else 0 : ℤ)
        (if x < -(2 * D.targetParameter τ (D.k - 1)) - 1 then 1 else 0) := by
  -- The first `k - 1` entries of twice the target parameter form the block `k - 2, k - 4, …`.
  have h_k : D.k % 2 = 0 := Nat.even_iff.1 D.k_even
  have h_falling (n : Fin (D.k - 1)) : 2 * D.targetParameter τ n = D.k - 2 - 2 * n := by
    rw [targetParameter_eq, ite_eq_left (by omega)]
    omega
  have h_rising (n : Fin (D.k - 1)) : -(D.k - 2 - 2 * n : ℤ) - 1 = 1 - D.k + 2 * n := by ring
  -- The next entry lies far below this block.
  have h_next : D.targetParameter τ (D.k - 1) = D.halfGap - D.liftWeight 1 τ :=
    D.targetParameter_sub_one_add τ 0
  have h_centre : D.gap ≤ D.liftWeight 1 τ := D.nat_le_of_hasLogBound
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  rw [sum_range_succ, sum_range, sum_range, mem_Icc]
  simp only [h_falling, h_rising, sum_ite_lt_sub_two_mul, sum_ite_lt_add_two_mul, h_next]
  omega

/-- At the infinite place `τ` and with offset `0`, the entries of the parameters of the node
`(m, m)` of grid `Ỹ` (doubled, these are `-gridParam true`) and of grid `Y` (flag `false`)
alternate in decreasing order, the
first coming from `Ỹ`: for every integer `x`, the number of doubled entries above `x` on `Ỹ^m_m`,
less that on `Y^m_m`, is `0` or `1`. -/
lemma gridParam_interlace (x : ℤ) :
    (#{y' : D.GridIndex true D.m D.m | x < -D.gridParam true 0 D.m D.m τ y'} -
      #{y : D.GridIndex false D.m D.m | x < D.gridParam false 0 D.m D.m τ y} : ℤ) ∈ Icc 0 1 := by
  -- Count with the indicator `φ` of `x < y`, block by block. The difference lies between `φ s` and
  -- `φ (-s - 1)` for `s` twice the entry `r` of the target parameter; this sharper bound allows
  -- induction on `m`.
  have h_rank : D.r = D.k - 1 + D.m := by grind [D.r_add_one, D.k_pos]
  let φ (y : ℤ) : ℤ := if x < y then 1 else 0
  -- `g n y` is `⌊(y - x) / 2⌋` clamped to the interval `[0, n]`
  let g (n y : ℤ) : ℤ := max 0 (min n ((y - x) / 2))
  -- the counts over the blocks `A, A - 2, …` and `A, A + 2, …` of length `n`
  have h_falling (A : ℤ) (n : ℕ) : ∑ b : Fin n, φ (A - 2 * b) = g n (A + 1) :=
    sum_ite_lt_sub_two_mul x A n
  have h_rising (A : ℤ) (n : ℕ) : ∑ b : Fin n, φ (A + 2 * b) = g n (A + 2 * n - 1) :=
    sum_ite_lt_add_two_mul x A n
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  -- the counts on `Y^m_m` and on `Ỹ^m_m`, for a base of `Y` with `r` entries
  let countY (r m : ℕ) : ℤ := ∑ n ∈ range r, φ (2 * D.targetParameter τ n) +
    ∑ l ∈ range m, g D.t (2 * D.liftWeight (l + 1) τ + D.t) + ∑ l ∈ range m,
      g D.t (-2 * D.liftWeight (l + 1) τ + D.t)
  let countYTilde (r m : ℕ) : ℤ := ∑ n ∈ range (r + 1), φ (-(2 * D.targetParameter τ n) - 1) +
    ∑ l ∈ range m, g (D.t + 1) (-2 * D.liftWeight (l + 1) τ + D.t + 1) +
    ∑ l ∈ range m, g (D.t - 1) (2 * D.liftWeight (l + 1) τ + D.t - 1)
  have h_bound (m : ℕ) : countYTilde (D.k - 1 + m) m - countY (D.k - 1 + m) m ∈
      Icc (φ (2 * D.targetParameter τ (D.k - 1 + m)))
        (φ (-(2 * D.targetParameter τ (D.k - 1 + m)) - 1)) := by
    induction m with
    | zero => simpa [countY, countYTilde, φ] using D.sum_ite_targetParameter_sub_sum_ite_mem_Icc τ x
    | succ m ih =>
      -- The down blocks at `-w_(m+1)` lie between the entries `k - 1 + m` and `k + m` of the target
      -- parameter, and the up blocks at `w_(m+1)` between their negatives.
      have h_succ := D.liftWeight_succ (m + 1) τ
      have h_down :
          g (D.t + 1) (-2 * D.liftWeight (m + 1) τ + D.t + 1) - g D.t
            (-2 * D.liftWeight (m + 1) τ + D.t) ∈
            Icc (φ (2 * D.targetParameter τ (D.k - 1 + (m + 1))))
              (φ (2 * D.targetParameter τ (D.k - 1 + m))) := by
        rw [targetParameter_sub_one_add, targetParameter_sub_one_add]
        exact max_min_succ_sub_max_min_mem_Icc x (by omega) (by omega) (by omega)
      have h_up : g D.t (2 * D.liftWeight (m + 1) τ + D.t) - g (D.t - 1)
        (2 * D.liftWeight (m + 1) τ + D.t - 1) ∈
          Icc (φ (-(2 * D.targetParameter τ (D.k - 1 + m)) - 1))
            (φ (-(2 * D.targetParameter τ (D.k - 1 + (m + 1))) - 1)) := by
        rw [targetParameter_sub_one_add, targetParameter_sub_one_add]
        simpa only [sub_add_cancel, ← add_sub_assoc] using
          max_min_succ_sub_max_min_mem_Icc x (n := D.t - 1) (c := 2 * D.liftWeight (m + 1) τ)
            (by grind [D.t_odd.pos]) (by omega) (by omega)
      simp only [countY, countYTilde, ← add_assoc, sum_range_succ, mem_Icc] at ih h_down h_up ⊢
      omega
  have h_false : ∑ y, φ (D.gridParam false 0 D.m D.m τ y) = countY D.r D.m := by
    rw [← D.gridBlockEquiv.symm.sum_comp]
    simp [countY, gridParam_false, ← two_mul D.m, sum_prod_type, sum_range, h_falling]
  have h_true : ∑ y', φ ((-D.gridParam true 0 D.m D.m τ) y') = countYTilde D.r D.m := by
    rw [← D.gridBlockEquiv.symm.sum_comp]
    simp only [countYTilde, neg_gridParam_true, Equiv.apply_symm_apply, sum_sum_type, sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, h_rising, sum_range, Bool.toNat_true,
      Nat.cast_pred D.t_odd.pos, Nat.cast_succ]
    ring_nf
  push_cast [card_filter]
  change ∑ y', φ ((-D.gridParam true 0 D.m D.m τ) y') -
    ∑ y, φ (D.gridParam false 0 D.m D.m τ y) ∈ Icc 0 1
  rw [h_true, h_false, h_rank]
  exact Icc_subset_Icc (ite_nonneg zero_le_one le_rfl) (ite_le_one le_rfl zero_le_one) (h_bound D.m)

/-- For `i, j ≤ m` and offset `0`, all entries of the doubled parameter at the node `(i, j)` have
absolute value at most `⌈20 b⌉`, where `b = D.b = exp D.logB`. -/
lemma abs_gridParam_le (hi : i ≤ D.m) (hj : j ≤ D.m) (x : D.GridIndex z i j) :
    |D.gridParam z 0 i j τ x| ≤ ⌈20 * D.b⌉₊ := by
  -- each entry is bounded by `10 * w (2 * m)`
  have h_top : 10 * D.liftWeight (2 * D.m) τ ≤ ⌈20 * D.b⌉₊ := by
    rify
    linarith [D.liftWeight_le_two_mul_b (le_refl (2 * D.m)) τ, Nat.le_ceil (20 * D.b)]
  grw [← h_top, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind [targetParameter_eq]

/-- For `i, j ≤ m`, the node `(i, j)` of either grid has rank at most `2 * D.n m`, where
`D.n m = k + m (t + 1)`. -/
lemma card_gridIndex_le (hi : i ≤ D.m) (hj : j ≤ D.m) :
    Fintype.card (D.GridIndex z i j) ≤ 2 * D.n D.m :=
  calc
    _ = D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat) := D.card_gridIndex
    _ ≤ D.r + z.toNat + D.m * (D.t + z.toNat) + D.m * (D.t - z.toNat) := by gcongr
    _ ≤ 2 * (D.k + D.m * (D.t + 1)) := by grind [mul_tsub, Bool]

instance : Nonempty (D.GridIndex z i j) := by
  rw [← card_pos_iff, D.card_gridIndex]
  grind

end Nodes

end New.Data

end
