module

public import New.YoungDiagram.Grids.GridInterlacing
public import AutomorphicTheory.Weil.YoungDiagram.Parameters.CentreSystem
public import Representations.DiscreteSeries.YoungDiagram.Parameters.GridBlocks
public import AutomorphicTheory.Weil.YoungDiagram.Parameters.GridCentres

/-!
# Centres and parameter correspondence along grid steps

The parameter of a grid node consists of a stem and blocks centred at signed
lift weights. `gridCentres` specifies their lengths and signs, and
`isSeparated_gridCentres` proves the parity and separation conditions.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace SchurModule

open DiscreteSeries

/-- A positive lift stage raises the initial weight by at least two half gaps. -/
lemma two_mul_halfGap_le_liftWeightAt_succ (weight halfGap l : ℕ) :
    2 * halfGap ≤ liftWeightAt weight halfGap (l + 1) := by
  have h_mul : 2 * halfGap ≤ (2 * (l + 1) + 1) * halfGap :=
    Nat.mul_le_mul_right halfGap (by omega)
  simp only [liftWeightAt, shiftedWeightAt]
  omega

/-- A strict increase of the lift index contributes at least one full gap. -/
lemma liftWeightAt_add_two_mul_halfGap_le (weight halfGap : ℕ) {a b : ℕ} (h : a < b) :
    liftWeightAt weight halfGap a + 2 * halfGap ≤ liftWeightAt weight halfGap b := by
  simpa only [one_mul] using liftWeightAt_add_mul_gap_le weight halfGap (c := 1) h

/-- The initial block and the tail of the target parameter are both decreasing.
The first term of the tail lies below the end of the initial block. -/
lemma strictAnti_targetParameterAt (k weight halfGap : ℕ) (h_gap : k < halfGap) :
    StrictAnti (targetParameterAt k weight halfGap) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  simp only [targetParameterAt_eq]
  split_ifs with h_first h_next h_next
  · omega
  · omega
  · have h_index : n + 1 + 2 - k = 1 := by omega
    rw [h_index]
    have h_large : 2 * halfGap ≤ liftWeightAt weight halfGap 1 :=
      two_mul_halfGap_le_liftWeightAt_succ weight halfGap 0
    omega
  · have h_index : n + 1 + 2 - k = (n + 2 - k) + 1 := by omega
    rw [h_index]
    have h_step := liftWeightAt_add_mul_gap_le weight halfGap
      (a := n + 2 - k) (b := n + 2 - k + 1) (c := 1) le_rfl
    simp only [one_mul] at h_step
    omega

/-- Every entry of the target parameter is at most half the initial rank. -/
lemma two_mul_targetParameterAt_le (k weight halfGap n : ℕ) :
    2 * targetParameterAt k weight halfGap n ≤ k := by
  have h_large : halfGap ≤ liftWeightAt weight halfGap (n + 2 - k) := by
    have h_mul : 1 * halfGap ≤ (2 * (n + 2 - k) + 1) * halfGap :=
      Nat.mul_le_mul_right halfGap (by omega)
    simp only [liftWeightAt, shiftedWeightAt]
    omega
  rw [targetParameterAt_eq]
  split_ifs <;> omega

/-- Before the positive rank, each entry lies at least one half gap above the down centre. -/
lemma halfGap_le_targetParameterAt_add_liftWeightAt {k weight halfGap j p : ℕ}
    (h_size : k ≤ halfGap) (h_large : 2 * halfGap ≤ liftWeightAt weight halfGap j)
    (hp : p < positiveRankAt k j) :
    (halfGap : ℤ) ≤ targetParameterAt k weight halfGap p + liftWeightAt weight halfGap j := by
  rw [positiveRankAt] at hp
  rw [targetParameterAt_eq]
  split_ifs
  · omega
  · have h_step : liftWeightAt weight halfGap (p + 2 - k) ≤ liftWeightAt weight halfGap j := by
      simpa only [zero_mul, add_zero] using
        liftWeightAt_add_mul_gap_le weight halfGap (a := p + 2 - k) (b := j) (c := 0) (by omega)
    omega

/-- At or after the positive rank, each entry lies at least one half gap below the down centre. -/
lemma targetParameterAt_add_liftWeightAt_le_neg_halfGap {k weight halfGap j p : ℕ}
    (h_k : 0 < k) (hp : positiveRankAt k j ≤ p) :
    targetParameterAt k weight halfGap p + liftWeightAt weight halfGap j ≤ -(halfGap : ℤ) := by
  rw [positiveRankAt] at hp
  have h_step : liftWeightAt weight halfGap j + 2 * halfGap ≤ liftWeightAt weight halfGap (p + 2 - k) := by
    simpa only [one_mul] using
      liftWeightAt_add_mul_gap_le weight halfGap (a := j) (b := p + 2 - k) (c := 1) (by omega)
  rw [targetParameterAt_eq, ite_eq_right (by omega)]
  omega

/-- Target entries from distinct lift indices differ by at least a full gap. -/
lemma two_mul_halfGap_le_abs_targetParameterAt_sub {k weight halfGap n n' : ℕ}
    (h_size : k ≤ halfGap) (hne : n + 1 - k ≠ n' + 1 - k) :
    (2 * halfGap : ℤ) ≤ |targetParameterAt k weight halfGap n -
      targetParameterAt k weight halfGap n'| := by
  wlog h_lt : n + 1 - k < n' + 1 - k generalizing n n' with h_main
  · rw [abs_sub_comm]
    exact h_main hne.symm (by omega)
  have h_step : liftWeightAt weight halfGap (n + 1 - k + 1) + 2 * halfGap ≤
      liftWeightAt weight halfGap (n' + 1 - k + 1) :=
    liftWeightAt_add_two_mul_halfGap_le weight halfGap (by omega)
  have h_centre := two_mul_halfGap_le_liftWeightAt_succ weight halfGap (n + 1 - k)
  have h_index' : n' + 2 - k = n' + 1 - k + 1 := by omega
  rw [targetParameterAt_eq k weight halfGap n', ite_eq_right (by omega), h_index',
    targetParameterAt_eq, le_abs]
  split_ifs with h_first
  · omega
  · have h_index : n + 2 - k = n + 1 - k + 1 := by omega
    rw [h_index]
    omega

/-- A target entry with a negative grid sign is at least three half gaps from each occupied
down centre. The two target entries adjoining such a centre both have positive sign. -/
lemma three_mul_halfGap_le_abs_targetParameterAt_add_liftWeightAt
    {k weight halfGap o j n l : ℕ} (hl : l < j) (h_size : k ≤ halfGap)
    (h_large : 2 * (2 * halfGap) ≤ liftWeightAt weight halfGap (o + l + 1))
    (h_sign : New.Data.entrySign o j (n + 1 - k) ≠ 1) :
    (3 * halfGap : ℤ) ≤
      |targetParameterAt k weight halfGap n + liftWeightAt weight halfGap (o + l + 1)| := by
  have h_ne : n + 1 - k ≠ o + l ∧ n + 1 - k ≠ o + l + 1 := by
    grind [New.Data.entrySign_eq_ite]
  have h_above : n + 2 - k < o + l + 1 →
      liftWeightAt weight halfGap (n + 2 - k) + 2 * halfGap ≤ liftWeightAt weight halfGap (o + l + 1) :=
    liftWeightAt_add_two_mul_halfGap_le weight halfGap
  have h_below : o + l + 2 < n + 2 - k →
      liftWeightAt weight halfGap (o + l + 1) + 2 * (2 * halfGap) ≤
        liftWeightAt weight halfGap (n + 2 - k) :=
    fun h_lt ↦ liftWeightAt_add_mul_gap_le weight halfGap (by omega)
  rw [targetParameterAt_eq, le_abs]
  split_ifs <;> omega

/-- The positive rank determines on which side of the down centre an entry lies.
The separation on either side is at least one half gap. -/
lemma targetParameterAt_add_liftWeightAt_gap {k weight halfGap j : ℕ}
    (h_k : 0 < k) (h_size : k ≤ halfGap)
    (h_large : 2 * halfGap ≤ liftWeightAt weight halfGap j) (p : ℕ) :
    if p < positiveRankAt k j then
      (halfGap : ℤ) ≤ targetParameterAt k weight halfGap p + liftWeightAt weight halfGap j
    else
      targetParameterAt k weight halfGap p + liftWeightAt weight halfGap j ≤ -(halfGap : ℤ) := by
  split_ifs with hp
  · exact halfGap_le_targetParameterAt_add_liftWeightAt h_size h_large hp
  · exact targetParameterAt_add_liftWeightAt_le_neg_halfGap h_k (not_lt.1 hp)

end SchurModule

namespace Weil

open Finset Function
open New.Data (gridBlocks)

/-- The blocks of a grid node belong to its centre system. -/
lemma gridBlocks_subset_gridCentresAt {r t m o i j : ℕ} (z : Bool)
    (target : ℕ → ℤ) (weight : ℕ → ℕ) (hi : i ≤ m) (hj : o + j ≤ m) :
    gridBlocks o i j ⊆ (gridCentresAt r t m z target weight).centres :=
  disjSum_mono (range_subset_range.2 hi) (by grind)

/-- The grid entry sign counts the omitted down centres above the entry, adjusted by the offset. -/
lemma entrySign_eq_mul_gridCentresAt_sign {r t m o i j a : ℕ} {y : ℤ} (z : Bool)
    (target : ℕ → ℤ) (weight : ℕ → ℕ) (ha : a ≤ m)
    (h_up : ∀ l : ℕ, i ≤ l → y ≤ 2 * weight (l + 1))
    (h_down : ∀ l : ℕ, l ∉ Ico o (o + j) → (y < 2 * -(weight (l + 1) : ℤ) ↔ l < a)) :
    New.Data.entrySign o j a = (-1) ^ o *
      (gridCentresAt r t m z target weight).sign (gridBlocks o i j) y := by
  have h_set : {c ∈ (gridCentresAt r t m z target weight).centres \ gridBlocks o i j |
      (gridCentresAt r t m z target weight).IsBeyondOrientedCentre c y} =
      (range a \ Ico o (o + j)).map .inr := by
    ext c
    rw [mem_filter, mem_sdiff]
    rcases c with l | l
    · simpa [gridCentresAt, gridCentresOn, gridBlocks, CentreSystem.IsBeyondOrientedCentre] using
        fun _ ↦ h_up l
    · suffices (l < m ∧ l ∉ Ico o (o + j)) ∧ y < 2 * -(weight (l + 1) : ℤ) ↔
          l < a ∧ l ∉ Ico o (o + j) by
        simpa [gridCentresAt, gridCentresOn, gridBlocks, CentreSystem.IsBeyondOrientedCentre, -mem_Ico]
      grind
  have h_count : #(range a \ Ico o (o + j)) + min (a - o) j = a := by
    rw [card_sdiff, range_eq_Ico, Ico_inter_Ico, Nat.card_Ico, Nat.card_Ico]
    omega
  rw [CentreSystem.sign, h_set, card_map, New.Data.entrySign_eq_neg_one_pow, ← pow_add]
  exact neg_one_pow_congr (by grind)

/-- Undoing the lowering gives the doubled entries of the stem and of both families of blocks. -/
lemma gridParameterOnBlocks_add_lowering {r t m o i j : ℕ} {z : Bool}
    (target : ℕ → ℤ) (weight : ℕ → ℕ) (h_r : Odd r) (h_target : Injective target)
    (x : (Fin (r + z.toNat) ⊕ Fin i × Fin (t + z.toNat)) ⊕ Fin j × Fin (t - z.toNat)) :
    gridParameterOnBlocks t o z target weight x +
      (gridCentresAt r t m z target weight).lowering (gridBlocks o i j) =
      x.elim
        (Sum.elim (fun n : Fin (r + z.toNat) ↦ 2 * target n.val + z.toNat)
          fun (l, b) ↦ (2 * weight (l + 1) + (t + z.toNat : ℕ) - 1 - 2 * b : ℤ))
        fun (l, b) ↦ (2 * -weight (o + l + 1) + (t - z.toNat : ℕ) - 1 - 2 * b : ℤ) := by
  have h_lowering : (gridCentresAt r t m z target weight).lowering (gridBlocks o i j) =
      if z = false ∧ (j + i) % 2 = 1 then 1 else 0 := by
    simp only [CentreSystem.lowering, card_stem_gridCentresAt r t m z target weight h_target,
      gridBlocks, card_disjSum, card_range, Nat.card_Ico]
    grind
  rw [h_lowering, gridParameterOnBlocks]
  rcases x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- The grid's parity and separation follow from the odd stem and block ranks and the full gaps
between successive lift weights. -/
lemma isSeparated_gridCentresAt {k weight halfGap r t m : ℕ} (z : Bool)
    (h_k : 0 < k) (h_size : k + t + 1 ≤ halfGap) (h_r : Odd r) (h_t : Odd t) :
    (gridCentresAt r t m z (targetParameterAt k weight halfGap)
      (liftWeightAt weight halfGap)).IsSeparated (2 * halfGap - t - 2) := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_stem := card_stem_gridCentresAt r t m z (targetParameterAt k weight halfGap)
    (liftWeightAt weight halfGap) (strictAnti_targetParameterAt k weight halfGap (by omega)).injective
  refine ⟨?length_mod_two, ?odd_add_card, ?stem_far, ?block_far⟩
  case length_mod_two =>
    rw [h_stem]
    simp only [gridCentresAt, gridCentresOn]
    rintro (l | l) - <;> grind
  case odd_add_card =>
    rw [h_stem, gridCentresAt, gridCentresOn]
    grind
  case stem_far =>
    rintro c - y hy
    obtain ⟨n, -, rfl⟩ := mem_image.1 hy
    rcases c with l | l
    · have h_entry := two_mul_targetParameterAt_le k weight halfGap n
      have h_centre := two_mul_halfGap_le_liftWeightAt_succ weight halfGap l
      simp only [gridCentresAt, gridCentresOn, Sum.elim_inl, le_abs]
      omega
    · have h_centre := two_mul_halfGap_le_liftWeightAt_succ weight halfGap l
      have h_far := (lt_or_ge n (positiveRankAt k (l + 1))).imp
        (halfGap_le_targetParameterAt_add_liftWeightAt (by omega) h_centre)
        (targetParameterAt_add_liftWeightAt_le_neg_halfGap (weight := weight) (halfGap := halfGap) h_k)
      simp only [gridCentresAt, gridCentresOn, Sum.elim_inr, le_abs]
      omega
  case block_far =>
    rintro (l | l) - (l' | l') - hne y hy
    all_goals
      obtain ⟨b, hb, rfl⟩ := mem_centredBlock.1 hy
      have h_centre := two_mul_halfGap_le_liftWeightAt_succ weight halfGap l
      have h_centre' := two_mul_halfGap_le_liftWeightAt_succ weight halfGap l'
      have h_lt : l < l' → liftWeightAt weight halfGap (l + 1) + 2 * halfGap ≤
          liftWeightAt weight halfGap (l' + 1) :=
        fun h_lt ↦ liftWeightAt_add_two_mul_halfGap_le weight halfGap (by omega)
      have h_gt : l' < l → liftWeightAt weight halfGap (l' + 1) + 2 * halfGap ≤
          liftWeightAt weight halfGap (l + 1) :=
        fun h_lt ↦ liftWeightAt_add_two_mul_halfGap_le weight halfGap (by omega)
      simp only [gridCentresAt, gridCentresOn, Sum.elim_inl, Sum.elim_inr, le_abs, ne_eq,
        Sum.inl.injEq, Sum.inr.injEq] at hb hne ⊢
      omega

end Weil

namespace New.Data

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

/-! ### The centres of a grid and the blocks of its nodes -/

/-- The entries of the target parameter at `τ` are strictly decreasing. -/
lemma targetParameter_strictAnti : StrictAnti (targetParameterAt D.k (D.weight τ) D.halfGap) :=
  strictAnti_targetParameterAt D.k (D.weight τ) D.halfGap (by
    have h_size := D.k_add_t_add_one_le_halfGap
    omega)

/-- For `D.posRank j = D.k + j - 1 ≤ p`, the entry `p` of the target parameter lies at least
`D.halfGap` below the centre `-D.liftWeight j τ`. -/
lemma targetParameter_add_liftWeight_le_neg_halfGap {p : ℕ} (hp : D.posRank j ≤ p) :
    targetParameterAt D.k (D.weight τ) D.halfGap p + D.liftWeight j τ ≤ -D.halfGap :=
  targetParameterAt_add_liftWeightAt_le_neg_halfGap D.k_pos hp

/-- The centre `-D.liftWeight j τ` is at distance at least `D.halfGap` from the entries of
`targetParameterAt D.k (D.weight τ) D.halfGap`. The entry `p` lies above it if `p < D.posRank j = k + j - 1`, and below it
otherwise. -/
lemma targetParameter_add_liftWeight_gap (j : ℕ) (τ : D.Φ) (p : ℕ) :
    if p < D.posRank j then D.halfGap ≤ targetParameterAt D.k (D.weight τ) D.halfGap p + D.liftWeight j τ
    else targetParameterAt D.k (D.weight τ) D.halfGap p + D.liftWeight j τ ≤ -D.halfGap := by
  exact targetParameterAt_add_liftWeightAt_gap (weight := D.weight τ) (j := j)
    D.k_pos (by have h_size := D.k_add_t_add_one_le_halfGap; omega)
    (D.nat_le_of_hasLogBound : D.gap ≤ D.liftWeight j τ) p

/-- The centres of the grid `z` at `τ`: for `l < m` an up centre `w_(l+1)`, named `inl l`, and a
down centre `-w_(l+1)`, named `inr l`. The lengths are `t` in grid `Y`, and `t + 1` and `t - 1` in
grid `Ỹ`. The stem is the parameter on the base. In grid `Ỹ` this is the negative of the system of
the spaces `Ỹ^i_j`, whose up and down centres are exchanged. -/
def gridCentres (z : Bool) : CentreSystem (ℕ ⊕ ℕ) where
  centres := (range D.m).disjSum (range D.m)
  centre := Sum.elim (fun l : ℕ ↦ D.liftWeight (l + 1) τ) fun l : ℕ ↦ -D.liftWeight (l + 1) τ
  length := Sum.elim (fun _ : ℕ ↦ D.t + z.toNat) fun _ : ℕ ↦ D.t - z.toNat
  isUp := Sum.isLeft
  stem := (range (D.r + z.toNat)).image fun n : ℕ ↦ 2 * targetParameterAt D.k (D.weight τ) D.halfGap n + z.toNat

end Nodes

/-- At an infinite place `τ` of the field `D.E`, the centres `±w_(l+1)(τ)`, `l < m`, of the grid `z`
are separated by `Δ - t - 2`. The block lengths have the parity of the size of the stem, the
parameter on the base. For each centre `c`, the doubled entries of the stem and of the blocks of the
other centres are at distance at least `Δ - t - 2` plus the block length of `c` from `2c`. -/
lemma isSeparated_gridCentres {P : Parameters} (D : Data P) (τ : D.Φ) (z : Bool) :
    (D.gridCentres τ z).IsSeparated (D.gap - D.t - 2) :=
  isSeparated_gridCentresAt z D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd

end New.Data

end
