module

public import New.YoungDiagram.GridInterlacing
public import New.YoungDiagram.InsertBlock

/-!
# Centres and parameter correspondence along grid steps

The parameter of a grid node consists of a stem and blocks centred at signed
lift weights. `gridCentres` specifies their lengths and signs, and
`isSeparated_gridCentres` proves the parity and separation conditions.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

local grind_pattern liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-! ### The centres of a grid and the blocks of its nodes -/

/-- The entries of the target parameter at `τ` are strictly decreasing. -/
lemma targetParameter_strictAnti : StrictAnti (D.targetParameter τ) := by
  grind [strictAnti_nat_of_succ_lt, targetParameter_eq]

/-- The entries of the target parameter are at most `k / 2`. -/
lemma two_mul_targetParameter_le (n : ℕ) : 2 * D.targetParameter τ n ≤ D.k := by
  grind [targetParameter_eq]

lemma gap_le_liftWeight_succ (l : ℕ) : D.gap ≤ D.liftWeight (l + 1) τ := D.nat_le_of_hasLogBound

/-- For `l < l'`, the weight `D.liftWeight (l' + 1) τ` exceeds `D.liftWeight (l + 1) τ` by at least
the gap `D.gap`. -/
lemma liftWeight_succ_add_gap_le {l l' : ℕ} (h_lt : l < l') :
    D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ := by
  simpa only [one_mul] using
    D.liftWeight_add_mul_gap_le τ (a := l + 1) (b := l' + 1) (c := 1) (by omega)

/-- For `p < D.posRank j = D.k + j - 1`, the entry `p` of the target parameter at the infinite place
`τ` lies at least `D.halfGap` above the centre `-D.liftWeight j τ`: `D.halfGap ≤ D.targetParameter τ
p + D.liftWeight j τ`. -/
lemma halfGap_le_targetParameter_add_liftWeight {p : ℕ} (hp : p < D.posRank j) :
    D.halfGap ≤ D.targetParameter τ p + D.liftWeight j τ := by
  rw [posRank] at hp
  rw [targetParameter_eq]
  split_ifs with h_first
  · -- The entry is at least `-k`, small against `w_j ≥ D.gap = 2 halfGap`.
    have h_large : D.gap ≤ D.liftWeight j τ := D.nat_le_of_hasLogBound
    have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
    have h_gap : D.gap = 2 * D.halfGap := rfl
    omega
  · -- The entry is `halfGap - w_a` with `a = p + 2 - k ≤ j`.
    have h_index : p + 2 - D.k ≤ j := by omega
    rcases h_index.eq_or_lt with h_eq | h_lt
    · rw [h_eq, sub_add_cancel]
    · have h_below : D.liftWeight (p + 2 - D.k) τ + (if p + 2 - D.k + 1 < j then 2 else 1) * D.gap ≤
          D.liftWeight j τ := D.liftWeight_add_gap_le τ (p + 2 - D.k) j h_lt
      split_ifs at h_below <;> omega

/-- For `D.posRank j = D.k + j - 1 ≤ p`, the entry `p` of the target parameter lies at least
`D.halfGap` below the centre `-D.liftWeight j τ`. -/
lemma targetParameter_add_liftWeight_le_neg_halfGap {p : ℕ} (hp : D.posRank j ≤ p) :
    D.targetParameter τ p + D.liftWeight j τ ≤ -D.halfGap := by
  -- The entry is `halfGap - w_a` with `a = p + 2 - k > j`, and `w_a ≥ w_j + D.gap` with
  -- `D.gap = 2 halfGap`.
  rw [posRank] at hp
  have h_k : 0 < D.k := D.k_pos
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have h_above : D.liftWeight j τ + (if j + 1 < p + 2 - D.k then 2 else 1) * D.gap ≤ D.liftWeight
    (p + 2 - D.k) τ :=
    D.liftWeight_add_gap_le τ j (p + 2 - D.k) (by omega)
  rw [targetParameter_eq, ite_eq_right (by omega)]
  split_ifs at h_above <;> omega

/-- The centre `-D.liftWeight j τ` is at distance at least `D.halfGap` from the entries of
`D.targetParameter τ`. The entry `p` lies above it if `p < D.posRank j = k + j - 1`, and below it
otherwise. The two cases are `halfGap_le_targetParameter_add_liftWeight` and
`targetParameter_add_liftWeight_le_neg_halfGap`. -/
lemma targetParameter_add_liftWeight_gap (j : ℕ) (τ : D.Φ) (p : ℕ) :
    if p < D.posRank j then D.halfGap ≤ D.targetParameter τ p + D.liftWeight j τ
    else D.targetParameter τ p + D.liftWeight j τ ≤ -D.halfGap := by
  split_ifs with hp
  · exact D.halfGap_le_targetParameter_add_liftWeight τ hp
  · exact D.targetParameter_add_liftWeight_le_neg_halfGap τ (not_lt.1 hp)

/-- The centres of the grid `z` at `τ`: for `l < m` an up centre `w_(l+1)`, named `inl l`, and a
down centre `-w_(l+1)`, named `inr l`. The lengths are `t` in grid `Y`, and `t + 1` and `t - 1` in
grid `Ỹ`. The stem is the parameter on the base. In grid `Ỹ` this is the negative of the system of
the spaces `Ỹ^i_j`, whose up and down centres are exchanged. -/
def gridCentres (z : Bool) : CentreSystem (ℕ ⊕ ℕ) where
  centres := (range D.m).disjSum (range D.m)
  centre := Sum.elim (fun l : ℕ ↦ D.liftWeight (l + 1) τ) fun l : ℕ ↦ -D.liftWeight (l + 1) τ
  length := Sum.elim (fun _ : ℕ ↦ D.t + z.toNat) fun _ : ℕ ↦ D.t - z.toNat
  isUp := Sum.isLeft
  stem := (range (D.r + z.toNat)).image fun n : ℕ ↦ 2 * D.targetParameter τ n + z.toNat

/-- The centres whose blocks are present at the node `(i, j)` with offset `o`: the up centres
`l < i` and the down centres `o ≤ l < o + j`. -/
def gridBlocks (o i j : ℕ) : Finset (ℕ ⊕ ℕ) := (range i).disjSum (Ico o (o + j))

/-- The step from `(i, j)` to `(i + 1, j)` adds the up centre `i`. -/
lemma gridBlocks_succ_left (o i j : ℕ) :
    gridBlocks o (i + 1) j = insert (.inl i) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

/-- The step from `(i, j)` to `(i, j + 1)` adds the down centre `j + o`. -/
lemma gridBlocks_succ_right (o i j : ℕ) :
    gridBlocks o i (j + 1) = insert (.inr (j + o)) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

/-- The node `(i, j + 1)` with offset `o` has the centres of the node `(i, j)` with offset `o + 1`
and the down centre `o`. -/
lemma gridBlocks_succ_right_eq_insert_first (o i j : ℕ) :
    gridBlocks o i (j + 1) = insert (.inr o) (gridBlocks (o + 1) i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

lemma card_stem_gridCentres (z : Bool) : #(D.gridCentres τ z).stem = D.r + z.toNat := by
  have h_inj : Injective fun n : ℕ ↦ 2 * D.targetParameter τ n + z.toNat :=
    fun a b hab ↦ (D.targetParameter_strictAnti τ).injective (by simpa using hab)
  rw [gridCentres, card_image_of_injective _ h_inj, card_range]

/-- For `i ≤ D.m` and `o + j ≤ D.m`, the centres `gridBlocks o i j` of the node `(i, j)` with offset
`o` lie in the centres `(D.gridCentres τ z).centres` of the grid `z` at `τ`. -/
lemma gridBlocks_subset (z : Bool) (hi : i ≤ D.m) (hj : o + j ≤ D.m) :
    gridBlocks o i j ⊆ (D.gridCentres τ z).centres :=
  disjSum_mono (range_subset_range.2 hi) (by grind)

end Nodes

/-- At an infinite place `τ` of the field `D.E`, the centres `±w_(l+1)(τ)`, `l < m`, of the grid `z`
are separated by `Δ - t - 2`. The block lengths have the parity of the size of the stem, the
parameter on the base. For each centre `c`, the doubled entries of the stem and of the blocks of the
other centres are at distance at least `Δ - t - 2` plus the block length of `c` from `2c`. -/
lemma isSeparated_gridCentres {P : Parameters} (D : Data P) (τ : D.Φ) (z : Bool) :
    (D.gridCentres τ z).IsSeparated (D.gap - D.t - 2) := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  refine ⟨?length_mod_two, ?odd_add_card, ?stem_far, ?block_far⟩
  case length_mod_two =>
    rw [card_stem_gridCentres]
    simp only [gridCentres]
    rintro (l | l) - <;> grind [D.t_odd, D.r_odd]
  case odd_add_card =>
    rw [card_stem_gridCentres, gridCentres]
    grind [D.r_odd]
  case stem_far =>
    rintro c - y hy
    obtain ⟨n, -, rfl⟩ := mem_image.1 hy
    rcases c with l | l
    · have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
      have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      simp only [gridCentres, Sum.elim_inl, le_abs]
      omega
    · have h_far : D.halfGap ≤ D.targetParameter τ n + D.liftWeight (l + 1) τ ∨
          D.targetParameter τ n + D.liftWeight (l + 1) τ ≤ -D.halfGap :=
        (lt_or_ge n (D.posRank (l + 1))).imp (D.halfGap_le_targetParameter_add_liftWeight τ)
          (D.targetParameter_add_liftWeight_le_neg_halfGap τ)
      simp only [gridCentres, Sum.elim_inr, le_abs]
      omega
  case block_far =>
    -- in all four cases the two centres are at least `D.gap` apart
    rintro (l | l) - (l' | l') - hne y hy
    all_goals
      obtain ⟨b, hb, rfl⟩ := mem_centredBlock.1 hy
      have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      have h_centre' : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      have h_lt : l < l' → D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      have h_gt : l' < l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (l + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      simp only [gridCentres, Sum.elim_inl, Sum.elim_inr, le_abs, ne_eq, Sum.inl.injEq,
        Sum.inr.injEq] at hb hne ⊢
      omega

section Entries

variable {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-- The sign `entrySign o j a` is `-1` if `o + a + min (a - o) j` is odd and `1` otherwise. Let
`a ≤ D.m`. Let `y` be a doubled entry with `y ≤ 2 * D.liftWeight (l + 1) τ` for all `l ≥ i`. For `l`
outside `[o, o + j)`, let `y < -2 * D.liftWeight (l + 1) τ` hold exactly if `l < a`. Then
`entrySign o j a` is `(-1) ^ o` times the sign of `y` in `D.gridCentres τ z`, the centres of grid
`z` at the place `τ` (`CentreSystem.sign`). -/
lemma entrySign_eq_mul_sign {a : ℕ} {y : ℤ} (ha : a ≤ D.m)
    (h_up : ∀ l : ℕ, i ≤ l → y ≤ 2 * D.liftWeight (l + 1) τ)
    (h_down : ∀ l : ℕ, l ∉ Ico o (o + j) → (y < 2 * -(D.liftWeight (l + 1) τ : ℤ) ↔ l < a)) :
    entrySign o j a = (-1) ^ o * (D.gridCentres τ z).sign (gridBlocks o i j) y := by
  have h_set : {c ∈ (D.gridCentres τ z).centres \ gridBlocks o i j |
      (D.gridCentres τ z).CountsFor c y} = (range a \ Ico o (o + j)).map .inr := by
    ext c
    rw [mem_filter, mem_sdiff]
    rcases c with l | l
    · simpa [gridCentres, gridBlocks, CentreSystem.CountsFor] using fun _ ↦ h_up l
    · suffices (l < D.m ∧ l ∉ Ico o (o + j)) ∧ y < 2 * -(D.liftWeight (l + 1) τ : ℤ) ↔
          l < a ∧ l ∉ Ico o (o + j) by
        simpa [gridCentres, gridBlocks, CentreSystem.CountsFor, -mem_Ico]
      grind
  have h_count : #(range a \ Ico o (o + j)) + min (a - o) j = a := by
    rw [card_sdiff, range_eq_Ico, Ico_inter_Ico, Nat.card_Ico, Nat.card_Ico]
    omega
  rw [CentreSystem.sign, h_set, card_map, entrySign_eq_neg_one_pow, ← pow_add]
  exact neg_one_pow_congr (by grind)

/-- The doubled entries at the node `(i, j)` of grid `z` with offset `o` and the infinite place `τ`,
after the lowering is undone; the lowering is `1` in grid `Y` for odd `i + j`, else `0`. Read `z` as
`0` or `1`, and put `λ_n = D.targetParameter τ n` and `w_a = D.liftWeight a τ`. The base entry with
number `n` is `2 λ_n + z`. The entry at the position `b` of the block `l` is
`2 w_(l+1) + (t + z) - 1 - 2 b` for a block of the first kind (`l < i`) and
`-2 w_(o+l+1) + (t - z) - 1 - 2 b` for a block of the second kind (`l < j`). -/
lemma gridParam_add_lowering (τ : D.Φ) (x : D.GridIndex z i j) :
    D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j) =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + z.toNat) ↦ 2 * D.targetParameter τ n.val + z.toNat)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + (D.t + z.toNat : ℕ) - 1 - 2 * b : ℤ))
        fun (l, b) ↦ (2 * -D.liftWeight (o + l + 1) τ + (D.t - z.toNat : ℕ) - 1 - 2 * b : ℤ) := by
  have h_lowering : (D.gridCentres τ z).lowering (gridBlocks o i j) =
      if z = false ∧ (j + i) % 2 = 1 then 1 else 0 := by
    simp only [CentreSystem.lowering, card_stem_gridCentres, gridBlocks, card_disjSum, card_range,
      Nat.card_Ico]
    grind
  rw [h_lowering, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- Take two entries of the target parameter with numbers `n` and `n'`, where
`n + 1 - D.k ≠ n' + 1 - D.k` (truncated subtraction). They differ by at least the gap `D.gap`. -/
lemma gap_le_abs_targetParameter_sub {n n' : ℕ} (hne : n + 1 - D.k ≠ n' + 1 - D.k) :
    D.gap ≤ |D.targetParameter τ n - D.targetParameter τ n'| := by
  wlog h_lt : n + 1 - D.k < n' + 1 - D.k generalizing n n' with h_main
  · rw [abs_sub_comm]
    exact h_main hne.symm (by omega)
  -- The later entry is `halfGap - w_(a+1)` with `a = n' + 1 - k` positive.
  have h_step : D.liftWeight (n + 1 - D.k + 1) τ + D.gap ≤ D.liftWeight (n' + 1 - D.k + 1) τ :=
    D.liftWeight_succ_add_gap_le τ h_lt
  have h_centre : D.gap ≤ D.liftWeight (n + 1 - D.k + 1) τ :=
    D.gap_le_liftWeight_succ τ (n + 1 - D.k)
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  grind [targetParameter_eq]

/-- For `l < j`, if the base entry with number `n` at the node `(i, j)` with offset `o` has sign
`entrySign o j (n + 1 - D.k) ≠ 1`, then `D.targetParameter τ n` is at distance at least
`3 * D.halfGap` from the block centre `-D.liftWeight (o + l + 1) τ`. The reason is that the two
entries of the target parameter next to this centre have the sign `+1`. -/
lemma three_mul_halfGap_le_abs_targetParameter_add_liftWeight {n l : ℕ} (hl : l < j)
    (h_sign : entrySign o j (n + 1 - D.k) ≠ 1) :
    3 * D.halfGap ≤ |D.targetParameter τ n + D.liftWeight (o + l + 1) τ| := by
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have h_ne : n + 1 - D.k ≠ o + l ∧ n + 1 - D.k ≠ o + l + 1 := by grind [entrySign_eq_ite]
  have h_above : n + 2 - D.k < o + l + 1 →
      D.liftWeight (n + 2 - D.k) τ + D.gap ≤ D.liftWeight (o + l + 1) τ := by
    intro h_lt
    simpa only [one_mul] using D.liftWeight_add_mul_gap_le τ (c := 1) (by omega)
  have h_below : o + l + 2 < n + 2 - D.k →
      D.liftWeight (o + l + 1) τ + 2 * D.gap ≤ D.liftWeight (n + 2 - D.k) τ := by
    intro h_lt
    exact D.liftWeight_add_mul_gap_le τ (by omega)
  have h_far : 2 * D.gap ≤ D.liftWeight (o + l + 1) τ := D.nat_le_of_hasLogBound
  rw [targetParameter_eq, le_abs]
  split_ifs <;> omega

end Entries

end New.Data

end
