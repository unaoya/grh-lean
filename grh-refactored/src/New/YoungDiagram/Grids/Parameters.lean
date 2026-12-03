module

public import New.YoungDiagram.Grids.GridCentres

/-!
# Correspondence of the parameters across grid steps

`hasBlockEntriesAndSigns_gridParam` identifies the parameter and signs of a node with those
of its centre system. Each step inserts one block and satisfies
`ThetaLift.ParamsCorrespond` for the weights at the two ends.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

open Fintype Function Finset BlockIndex Exchange

/-- At an infinite place `τ` the doubled parameter of the node `(i, j)` of grid `z` with offset `o`
takes distinct values at distinct indices. -/
lemma gridParam_injective {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ) :
    Injective (D.gridParam z o i j τ) := by
  intro x y hxy
  have h_eq : D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j) =
      D.gridParam z o i j τ y + (D.gridCentres τ z).lowering (gridBlocks o i j) := by rw [hxy]
  rw [gridParam_add_lowering, gridParam_add_lowering] at h_eq
  -- The base entries are distinct. The blocks are short against the distance of their centres
  -- from each other and from the base entries.
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have h_base (n n' : ℕ) (h_row : D.targetParameter τ n = D.targetParameter τ n') : n = n' :=
    (D.targetParameter_strictAnti τ).injective h_row
  have h_stem (n : ℕ) : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
  have h_centre (l : ℕ) : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
  have h_apart (l l' : ℕ) (h_near : |(D.liftWeight (l + 1) τ - D.liftWeight (l' + 1) τ : ℤ)| <
    D.gap) : l = l' := by
    have h_lt : l < l' → D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
      D.liftWeight_succ_add_gap_le τ
    have h_gt : l' < l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (l + 1) τ :=
      D.liftWeight_succ_add_gap_le τ
    rw [abs_lt] at h_near
    omega
  have h_far (n l : ℕ) :
      D.halfGap ≤ D.targetParameter τ n + D.liftWeight l τ ∨ D.targetParameter τ n + D.liftWeight l
        τ ≤
        -D.halfGap :=
    (lt_or_ge n (D.posRank l)).imp (D.halfGap_le_targetParameter_add_liftWeight τ)
      (D.targetParameter_add_liftWeight_le_neg_halfGap τ)
  refine D.gridBlockEquiv.injective ?_
  revert h_eq
  -- Each index lies in the base, in an up block or in a down block.
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩ <;>
    rcases D.gridBlockEquiv y with (⟨n', hn'⟩ | ⟨⟨l', hl'⟩, b', hb'⟩) | ⟨⟨l', hl'⟩, b', hb'⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Fin.mk.injEq, reduceCtorEq]
  · grind only [h_base n n']
  · grind only [h_stem n, h_centre l']
  · grind only [h_far n (o + l' + 1)]
  · grind only [h_stem n', h_centre l]
  · grind [h_apart l l']
  · grind only [h_centre l, h_centre (o + l')]
  · grind only [h_far n' (o + l + 1)]
  · grind only [h_centre l', h_centre (o + l)]
  · grind [h_apart (o + l) (o + l')]

section Steps

variable {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-- Each entry of the doubled parameter `D.gridParam z o i j τ` at the node `(i, j)` has the parity
of `card (D.GridIndex z i j) - 1`, the size of the index set minus one. -/
lemma even_gridParam_add_card_sub_one (x : D.GridIndex z i j) :
    Even (D.gridParam z o i j τ x + card (D.GridIndex z i j) - 1) := by
  have h_t : D.t % 2 = 1 := Nat.odd_iff.1 D.t_odd
  have h_rank : card (D.GridIndex z i j) % 2 = (if z then 0 else (i + j + 1) % 2) :=
    D.card_gridIndex_mod_two z i j
  generalize card (D.GridIndex z i j) = N at h_rank ⊢
  rw [Int.even_iff, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- At the infinite place `τ`, two entries of the doubled parameter at a node whose signs differ
are at least `2 * D.gap = 4 * D.halfGap` apart. -/
lemma two_mul_gap_le_abs_gridParam_sub {x y : D.GridIndex z i j}
    (h_sign : D.gridSigns z o i j x ≠ D.gridSigns z o i j y) :
    2 * D.gap ≤ |D.gridParam z o i j τ x - D.gridParam z o i j τ y| := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  wlog h_neg : D.gridSigns z o i j x ≠ 1 generalizing x y with h_main
  · rw [abs_sub_comm]
    exact h_main h_sign.symm (by grind)
  -- The added blocks have the sign `+1`, so `x`, of sign `-1`, is a base index.
  obtain ⟨n, hx⟩ : ∃ n : Fin (D.r + z.toNat), D.gridBlockEquiv x = .inl (.inl n) := by
    rcases hx : D.gridBlockEquiv x with (n | p) | p <;> simp_all [gridSigns, gridSignsOnBlocks]
  rw [← add_sub_add_right_eq_sub _ _ ((D.gridCentres τ z).lowering (gridBlocks o i j)),
    gridParam_add_lowering, gridParam_add_lowering]
  rcases hy : D.gridBlockEquiv y with (n' | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩ <;>
    simp only [gridSigns, gridSignsOnBlocks, hx, hy, Sum.elim_inl, Sum.elim_inr, le_abs] at h_sign h_neg ⊢
  · -- `y` lies in the base
    have h_far : D.gap ≤ |D.targetParameter τ n - D.targetParameter τ n'| :=
      D.gap_le_abs_targetParameter_sub τ fun h_eq ↦ h_sign (by rw [h_eq])
    grind
  · -- `y` lies in an up block
    have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
    have h_centre : 2 * D.gap ≤ D.liftWeight (l + 1) τ := D.nat_le_of_hasLogBound
    omega
  · -- `y` lies in a down block
    have h_far : 3 * D.halfGap ≤ |D.targetParameter τ n + D.liftWeight (o + l + 1) τ| :=
      D.three_mul_halfGap_le_abs_targetParameter_add_liftWeight τ hl h_neg
    grind

/-- The doubled parameter `D.gridParam z o i j τ` at the node `(i, j)` with offset `o` has, at the
infinite place `τ`, the gap `D.gap` for the signs of the node (`HasGap`): its entries are distinct,
have the parity of the rank minus one, and differ by at least `2 * D.gap` where the signs differ. -/
lemma hasGap_gridParam (z : Bool) (o i j : ℕ) : (D.gridParam z o i j τ).HasGap D.gap where
  injective := D.gridParam_injective τ
  parity := D.even_gridParam_add_card_sub_one τ
  gap _ _ := D.two_mul_gap_le_abs_gridParam_sub τ

/-- Let `o + j ≤ m`, with `o = 0` (the grids) or `i = 0` (the triangles). For every infinite place
`τ`, the sign at the index `x` of the node `(i, j)` with offset `o` is `(-1) ^ o * (-1) ^ N`. Let
`y` be the doubled entry `gridParam` at `τ` and `x`, plus `1` if the stem of `D.gridCentres τ z` and
the set `gridBlocks o i j` both have odd size. Then `N` is the number of centres outside
`gridBlocks o i j` that are up and below `y / 2`, or down and above `y / 2`. -/
lemma gridSigns_eq_mul_sign (hj : o + j ≤ D.m) (h_zero : o = 0 ∨ i = 0) (x : D.GridIndex z i j) :
    D.gridSigns z o i j x = (-1) ^ o * (D.gridCentres τ z).sign (gridBlocks o i j)
      (D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j)) := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  rw [gridParam_add_lowering, gridSigns, gridSignsOnBlocks]
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply]
  · -- A base entry with number `n` lies below the down centres `l' < n + 1 - k`.
    have h_rank : D.r + 1 = D.k + D.m := D.r_add_one
    refine D.entrySign_eq_mul_sign τ (by omega) (fun l' _ ↦ ?_) fun l' _ ↦ ?_
    · have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
      have h_centre : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      omega
    · have h_above : n < D.k + (l' + 1) - 1 → D.halfGap ≤ D.targetParameter τ n + D.liftWeight
        (l' + 1)
        τ :=
        D.halfGap_le_targetParameter_add_liftWeight τ
      have h_below : D.k + (l' + 1) - 1 ≤ n → D.targetParameter τ n + D.liftWeight (l' + 1) τ ≤
        -D.halfGap :=
        D.targetParameter_add_liftWeight_le_neg_halfGap τ
      omega
  · -- An up block lies above all down centres, and it occurs only for `o = 0`.
    obtain rfl : o = 0 := by omega
    have h_sign : entrySign 0 j 0 = 1 := by simp [entrySign_eq_neg_one_pow]
    refine h_sign.symm.trans
      (D.entrySign_eq_mul_sign τ D.m.zero_le (fun l' hl' ↦ ?_) fun l' _ ↦ ?_)
    · have h_far : D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ (by omega)
      omega
    · have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      omega
  · -- The missing down centres above a down block are those with `l' < o`.
    have h_sign : entrySign o j o = 1 := by simp [entrySign_eq_neg_one_pow, ← two_mul]
    refine h_sign.symm.trans
      (D.entrySign_eq_mul_sign τ (by omega) (fun l' _ ↦ ?_) fun l' hl' ↦ ?_)
    · have h_centre : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      omega
    · have h_lt : l' < o + l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (o + l + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      have h_gt : o + l < l' → D.liftWeight (o + l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      rw [mem_Ico] at hl'
      omega

/-- Let `τ` be an infinite place of the field `D.E`, let `o + j ≤ m`, and let `o = 0` or `i = 0`.
The doubled parameter at `τ` of the node `(i, j)` of grid `z` with offset `o` is the parameter of
the set `gridBlocks o i j` in the system `D.gridCentres τ z`. -/
lemma hasBlockEntriesAndSigns_gridParam (τ : D.Φ) (z : Bool) (hj : o + j ≤ D.m)
    (h_zero : o = 0 ∨ i = 0) :
    (D.gridCentres τ z).HasBlockEntriesAndSigns (gridBlocks o i j) ((-1) ^ o)
      (D.gridParam z o i j τ) := by
  refine ⟨?_, ?_, D.gridSigns_eq_mul_sign τ hj h_zero⟩
  · rw [card_gridIndex, CentreSystem.rank, card_stem_gridCentres]
    simp [gridBlocks, gridCentres, add_assoc]
  · have h_shift (p : ℕ → Prop) :
        (∃ l : ℕ, (o ≤ l ∧ l < o + j) ∧ p l) ↔ ∃ l < j, p (o + l) :=
      ⟨fun ⟨l, hl, hp⟩ ↦ ⟨l - o, by grind⟩, fun ⟨l, h_lt, hp⟩ ↦ ⟨o + l, by omega, hp⟩⟩
    ext y
    simp only [gridParam_add_lowering, mem_image, mem_univ, true_and]
    rw [D.gridBlockEquiv.exists_congr_left]
    simp [CentreSystem.entries, CentreSystem.block, gridCentres, gridBlocks, mem_centredBlock,
      Fin.exists_iff, h_shift, or_assoc, eq_comm (a := y)]

/-! ### The parameters at the two ends of a step correspond -/

/-- The separation `D.gap - D.t - 2` of the centres is at least `500 (N + N') ^ 3` for the ranks
`N`, `N'` of two nodes `(i, j)`, `(i', j')` of a grid with `i, j, i', j' ≤ m`. -/
lemma mul_card_gridIndex_add_pow_three_le {i' j' : ℕ} (hi : i ≤ D.m) (hj : j ≤ D.m) (hi' : i' ≤ D.m)
    (hj' : j' ≤ D.m) :
    500 * (card (D.GridIndex z i j) + card (D.GridIndex z i' j')) ^ 3 ≤ D.gap - D.t - 2 := by
  have h_size : 500 * (2 * D.n D.m + 2 * D.n D.m) ^ 3 + D.t + 2 ≤ D.gap := D.nat_le_of_hasLogBound
  grw [D.card_gridIndex_le hi hj, D.card_gridIndex_le hi' hj']
  omega

/-- For `i + 1 ≤ D.m`, `j ≤ D.m` and offset `0`, the negated parameters of the nodes `(i, j)` and
`(i + 1, j)` correspond (`ParamsCorrespond`). The weight of a node with `N` indices is
`D.gridWeight z i`. The step inserts the block of the up centre `D.liftWeight (i + 1) τ`. -/
lemma paramsCorrespond_grid_succ_left (z : Bool) (i j : ℕ) (hi : i + 1 ≤ D.m) (hj : j ≤ D.m) :
    ParamsCorrespond (D.gridWeight z i (D.GridIndex z i j))
      (D.gridWeight z i (D.GridIndex z (i + 1) j))
      (-D.gridParam z 0 i j) (-D.gridParam z 0 (i + 1) j)
      (D.gridSigns z 0 i j) (D.gridSigns z 0 (i + 1) j) := by
  intro τ
  -- In grid `Ỹ` (`z = true`) the ranks are even, so the two roundings of half the rank agree.
  have h_weight (a : ℕ) : D.gridWeight z i (D.GridIndex z a j) τ =
      -(D.gridCentres τ z).centre (.inl i) + ((card (D.GridIndex z a j) : ℤ) + 1) / 2 := by
    simp only [gridWeight, gridCentres, Sum.elim_inl]
    grind [D.card_gridIndex_mod_two z a j]
  have h_param (a : ℕ) :
      (D.gridCentres τ z).HasBlockEntriesAndSigns (gridBlocks 0 a j) ((-1) ^ 0)
        (D.gridParam z 0 a j τ) :=
    D.hasBlockEntriesAndSigns_gridParam τ z (by omega) (.inl rfl)
  rw [h_weight, h_weight]
  exact (h_param i).isBlockRule_neg_insert_of_up (h_param (i + 1)) (gridBlocks_succ_left 0 i j)
    (D.isSeparated_gridCentres τ z) (D.gridBlocks_subset τ z (by omega) (by omega))
    (inl_mem_disjSum.2 (mem_range.2 hi)) (by simp [gridBlocks])
    (D.mul_card_gridIndex_add_pow_three_le (by omega) hj hi hj) rfl

/-- The weight of the character of a step that inserts the block of the down centre `-w_(l+1)` is
this centre plus half the rank of the node, rounded down. -/
lemma gridWeight_not (z : Bool) (l i j : ℕ) :
    D.gridWeight (!z) l (D.GridIndex z i j) τ =
      (D.gridCentres τ z).centre (.inr l) + (card (D.GridIndex z i j) : ℤ) / 2 := by
  -- In grid `Ỹ` (`z = true`) the ranks are even, so the two roundings of half the rank agree.
  simp only [gridWeight, gridCentres, Sum.elim_inr]
  grind [D.card_gridIndex_mod_two z i j]

/-- The parameters correspond along the edge from `(i, j)` to `(i, j + 1)`, in the grids (`o = 0`)
and in the triangles (`i = 0`). At each infinite place `τ` they satisfy the block rule `IsBlockRule`
for the weights `D.gridWeight (!z) (j + o)` of the two nodes (see `gridWeight_not`). The step
inserts the block of the down centre `-D.liftWeight (j + o + 1) τ`. -/
lemma paramsCorrespond_grid_succ_right (z : Bool) (o i j : ℕ) (hi : i ≤ D.m)
    (hj : j + 1 + o ≤ D.m) (h_zero : o = 0 ∨ i = 0) :
    ParamsCorrespond (D.gridWeight (!z) (j + o) (D.GridIndex z i j))
      (D.gridWeight (!z) (j + o) (D.GridIndex z i (j + 1)))
      (D.gridParam z o i j) (D.gridParam z o i (j + 1))
      (D.gridSigns z o i j) (D.gridSigns z o i (j + 1)) := by
  intro τ
  have h_param (b : ℕ) (hb : b ≤ j + 1) :
      (D.gridCentres τ z).HasBlockEntriesAndSigns (gridBlocks o i b) ((-1) ^ o)
        (D.gridParam z o i b τ) :=
    D.hasBlockEntriesAndSigns_gridParam τ z (by omega) h_zero
  have h_centre : .inr (j + o) ∈ (D.gridCentres τ z).centres :=
    inr_mem_disjSum.2 (mem_range.2 (by omega))
  rw [gridWeight_not, gridWeight_not]
  exact (h_param j j.le_succ).isBlockRule_insert_of_down (h_param (j + 1) le_rfl)
    (gridBlocks_succ_right o i j) (D.isSeparated_gridCentres τ z)
    (D.gridBlocks_subset τ z hi (by omega)) h_centre (by simp [gridBlocks, add_comm])
    (D.mul_card_gridIndex_add_pow_three_le hi (by omega) hi (by omega)) rfl

end Steps

/-- Adding the first block of an interval, for `i + j < m`: the node `(0, j)` with offset `i + 1`
and the node `(0, j + 1)` with offset `i` have corresponding negated parameters: at each infinite
place they satisfy the block rule `IsBlockRule` for the weight that is, at each end, the rank `N`
minus `D.gridWeight (!z) i`. -/
lemma paramsCorrespond_neg_gridParam_insert_first {j : ℕ} {P : Parameters} (D : Data P) {z : Bool}
    {i : ℕ} (hij : i + j < D.m) :
    ParamsCorrespond
      (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
      (fun τ : D.Φ ↦
        card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
      (-D.gridParam z (i + 1) 0 j) (-D.gridParam z i 0 (j + 1))
      (D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) := by
  -- The signs at the offsets `i + 1` and `i` carry opposite common factors. So insert the block of
  -- `-w_(i+1)` on the opposite of the smaller space, and negate.
  suffices h_opposite : ParamsCorrespond (D.gridWeight (!z) i (D.GridIndex z 0 j))
      (D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)))
      (D.gridParam z (i + 1) 0 j) (D.gridParam z i 0 (j + 1))
      (-D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) by
    simpa only [neg_neg] using h_opposite.neg
  intro τ
  have h_small : (D.gridCentres τ z).HasBlockEntriesAndSigns (gridBlocks (i + 1) 0 j) ((-1) ^ i)
      (toHCParam (-D.gridSigns z (i + 1) 0 j) (D.gridParam z (i + 1) 0 j τ)) := by
    simpa only [pow_succ, mul_neg_one, neg_neg] using
      (D.hasBlockEntriesAndSigns_gridParam τ z (o := i + 1) (j := j)
        (by omega) (.inr rfl)).neg_signs
  have h_large : (D.gridCentres τ z).HasBlockEntriesAndSigns (gridBlocks i 0 (j + 1)) ((-1) ^ i)
      (D.gridParam z i 0 (j + 1) τ) := D.hasBlockEntriesAndSigns_gridParam τ z (by omega) (.inr rfl)
  have h_centre : .inr i ∈ (D.gridCentres τ z).centres :=
    inr_mem_disjSum.2 (mem_range.2 (by omega))
  rw [gridWeight_not, gridWeight_not]
  exact h_small.isBlockRule_insert_of_down h_large
    (gridBlocks_succ_right_eq_insert_first i 0 j) (D.isSeparated_gridCentres τ z)
    (D.gridBlocks_subset τ z D.m.zero_le (by omega)) h_centre (by simp [gridBlocks])
    (D.mul_card_gridIndex_add_pow_three_le D.m.zero_le (by omega) D.m.zero_le (by omega)) rfl

/-- Adding or removing the first block of an interval, for `i + j < m`: the negated parameters of
the node `(0, j)` with offset `i + 1` and of the node `(0, j + 1)` with offset `i` correspond, in
both directions. -/
lemma paramsCorrespond_leftPair {j : ℕ} {P : Parameters} (D : Data P) {i : ℕ} (z : Bool)
    (hij : i + j < D.m) :
    ParamsCorrespond
        (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
        (fun τ : D.Φ ↦
          card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
        (-D.gridParam z (i + 1) 0 j) (-D.gridParam z i 0 (j + 1))
        (D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) ∧
      ParamsCorrespond
        (fun τ : D.Φ ↦
          card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
        (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
        (-D.gridParam z i 0 (j + 1)) (-D.gridParam z (i + 1) 0 j)
        (D.gridSigns z i 0 (j + 1)) (D.gridSigns z (i + 1) 0 j) :=
  ⟨D.paramsCorrespond_neg_gridParam_insert_first hij,
    (D.paramsCorrespond_neg_gridParam_insert_first hij).symm⟩

end New.Data

end
