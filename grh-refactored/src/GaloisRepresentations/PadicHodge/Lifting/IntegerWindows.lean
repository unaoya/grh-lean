module

public import Foundations.LinearAlgebra.Base

/-!
# Integer windows and p-adic valuation sums

`PadicHodge.Lift.FitsWindows` places integers in a central interval and one signed far interval.
`PadicHodge.Lift.NoMultipleNear` excludes nonzero multiples of `p` from the windows around
`0`, `b` and `-b`. The counting bounds sum the valuations of the integers in one window
or the union of two windows by counting multiples of powers of `p`.

## Relation to the literature

Source: undetermined. Elementary counts of p-adic valuations of integers in windows; no reference is
recorded here.
-/

open MatrixAlgebra

@[expose] public section

noncomputable section

open Finset Int

namespace PadicHodge.Lift

/-- Every element of `U` lies in the low window `[-η, η]` or in the far window `ε [b, b + W]`, where
`ε` is a sign. -/
abbrev FitsWindows (η : ℕ) (ε : ℤˣ) (b W : ℕ) (U : Finset ℤ) : Prop :=
  ∀ u ∈ U,
    (-η ≤ u ∧ u ≤ η) ∨
    ((ε : ℤ) = 1 ∧ b ≤ u ∧ u ≤ b + W) ∨
    ((ε : ℤ) = -1 ∧ b ≤ -u ∧ -u ≤ b + W)

/-- A set that lies in the union of the low window `[-η, η]` and a far window `± [b, b + V]` is
bounded above by `b + W` if `V + η ≤ W`. -/
lemma FitsWindows.le_add {η b V W : ℕ} {ρ : ℤˣ} {U : Finset ℤ}
    (hU : FitsWindows η ρ b V U) (hW : V + η ≤ W) {u : ℤ} (hu : u ∈ U) : u ≤ b + W := by
  obtain h_low | h_pos | h_neg := hU u hu <;> omega

/-- For jumps in opposite windows, `-(v + v')` is at most the maximum of `2 * η` and
`b + W + η`. Two low jumps give the first bound, and at most one jump can be in
a negative far window. -/
lemma FitsWindows.neg_add_le_max_of_opposite {η b W : ℕ} {ε : ℤˣ} {V V' : Finset ℤ}
    (hV : FitsWindows η (-ε) b W V) (hV' : FitsWindows η ε b W V') {v v' : ℤ}
    (hv : v ∈ V) (hv' : v' ∈ V') : -(v + v') ≤ max (2 * (η : ℤ)) ((b : ℤ) + W + η) := by
  have h_window : (-η ≤ v ∧ v ≤ η) ∨ (-(ε : ℤ) = 1 ∧ b ≤ v ∧ v ≤ b + W) ∨
      (-(ε : ℤ) = -1 ∧ b ≤ -v ∧ -v ≤ b + W) := hV v hv
  have h_window' := hV' v' hv'
  have h_near := le_max_left (2 * (η : ℤ)) ((b : ℤ) + W + η)
  have h_far := le_max_right (2 * (η : ℤ)) ((b : ℤ) + W + η)
  omega

/-- The integers within distance `n` of `0` or of `c`. -/
noncomputable abbrev twoWindows (n : ℕ) (c : ℤ) : Finset ℤ := Icc (-n : ℤ) n ∪ Icc (c - n) (c + n)

/-- The gap condition: `p` divides no nonzero integer within distance `n` of `0`, of `b` or
of `-b`. -/
def NoMultipleNear (p n : ℕ) (b : ℤ) : Prop :=
  ∀ y : ℤ, y ≠ 0 → |y| ≤ n ∨ |y - b| ≤ n ∨ |y + b| ≤ n → ¬(p : ℤ) ∣ y

/-- Under the gap condition, the only multiple of `p` in the windows of radius `n` around `0`,
`b` and `-b` is `0`. -/
lemma NoMultipleNear.eq_zero_of_dvd {p n : ℕ} {b y : ℤ} (h_gap : NoMultipleNear p n b)
    (hy : y ∈ twoWindows n b ∪ twoWindows n (-b)) (h_dvd : (p : ℤ) ∣ y) : y = 0 := by
  by_contra hy_ne
  exact h_gap y hy_ne (by grind) h_dvd

/-- Among the integers within `n` of `c` at most `2 n / q + 1` are multiples of `q`. -/
lemma card_filter_dvd_Icc_le (c : ℤ) (n : ℕ) {q : ℕ} (hq : 0 < q) :
    #{k ∈ Icc (c - n) (c + n) | (q : ℤ) ∣ k} ≤ 2 * n / q + 1 := by
  -- The map `k ↦ ⌊(k - (c - n)) / q⌋` is injective on the multiples, with values in `[0, 2 n / q]`.
  have hq_pos : (0 : ℤ) < q := natCast_pos.2 hq
  have h_card : #(Icc (0 : ℤ) (2 * n / q : ℕ)) = 2 * n / q + 1 := by
    rw [Int.card_Icc, sub_zero]
    norm_cast
  rw [← h_card]
  refine card_le_card_of_injOn (fun k ↦ (k - (c - n)) / q) ?_ ?_
  · intro k hk
    obtain ⟨h_lower, h_upper⟩ := mem_Icc.1 (mem_filter.1 hk).1
    refine mem_coe.2 (mem_Icc.2 ⟨ediv_nonneg (by omega) hq_pos.le, ?_⟩)
    exact_mod_cast Int.ediv_le_ediv hq_pos (by omega : k - (c - n) ≤ 2 * n)
  · intro k hk l hl h_eq
    obtain ⟨-, x, rfl⟩ := mem_filter.1 hk
    obtain ⟨-, y, rfl⟩ := mem_filter.1 hl
    simp only [sub_eq_neg_add _ (c - n), add_mul_ediv_left _ _ hq_pos.ne', add_right_inj] at h_eq
    rw [h_eq]

/-- Let `p` be prime, `n ≤ p m` and `|c| + n ≤ H`. The valuations `v_p(k)` of the integers `k`
within `n` of `c` add up to at most `4 m + ⌊log_p H⌋`, with `v_p(0) = 0`. -/
lemma sum_padicValInt_Icc_le {n p m H : ℕ} {c : ℤ} (hp : p.Prime) (hn : n ≤ p * m)
    (hH : |c| + n ≤ H) : ∑ k ∈ Icc (c - n) (c + n), padicValInt p k ≤ 4 * m + p.log H := by
  -- The valuation of `k` is at most the number of `i < log_p H` with `p ^ (i + 1) ∣ k`. For each
  -- `i`, count the multiples of `p ^ (i + 1)` in the interval.
  have : Fact p.Prime := ⟨hp⟩
  have h_val (k : ℤ) (hk : k ∈ Icc (c - n) (c + n)) :
      padicValInt p k ≤ #{i ∈ range (p.log H) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} := by
    have hk_le : k.natAbs ≤ H := by grind
    have h_log : padicValInt p k ≤ p.log H :=
      (padicValNat_le_nat_log _).trans (Nat.log_mono_right hk_le)
    refine (card_range _).ge.trans (card_le_card fun i hi ↦ mem_filter.2 ⟨?_, ?_⟩)
    · exact mem_range.2 ((mem_range.1 hi).trans_le h_log)
    · exact_mod_cast (padicValInt_dvd_iff _ _).2 (.inr (mem_range.1 hi))
  have h_count (i : ℕ) :
      #{k ∈ Icc (c - n) (c + n) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} ≤ 2 * m / p ^ i + 1 := by
    refine (card_filter_dvd_Icc_le c n (pow_pos hp.pos _)).trans (Nat.add_le_add_right ?_ 1)
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (Nat.div_le_of_le_mul (by linarith))
  have h_geom : ∑ i ∈ range (p.log H), 2 * m / p ^ i ≤ 4 * m := by
    have hp_le : p ≤ 2 * (p - 1) := by grind [hp.two_le]
    refine (Nat.geom_sum_le hp.two_le _ _).trans (Nat.div_le_of_le_mul ?_)
    linarith [Nat.mul_le_mul_left (2 * m) hp_le]
  calc
    _ ≤ ∑ k ∈ Icc (c - n) (c + n), #{i ∈ range (p.log H) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} :=
        sum_le_sum h_val
    _ = ∑ i ∈ range (p.log H), #{k ∈ Icc (c - n) (c + n) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} := by
        simpa only [card_filter] using sum_comm
    _ ≤ ∑ i ∈ range (p.log H), (2 * m / p ^ i + 1) := sum_le_sum fun i _ ↦ h_count i
    _ ≤ 4 * m + p.log H := by simpa [sum_add_distrib] using h_geom

/-- Let `p` be prime, `n ≤ p m` and `|c| + n ≤ H`. The sum of `v_p(k) + d` over the integers `k`
within `n` of `0` or of `c` is at most `8 m + 2 ⌊log_p H⌋ + (4 n + 2) d`. -/
lemma sum_twoWindows_le {n p d : ℕ} {c : ℤ} (hp : p.Prime) (m H : ℕ) (hn : n ≤ p * m)
    (hH : |c| + n ≤ H) :
    ∑ k ∈ twoWindows n c, (padicValInt p k + d) ≤ 8 * m + 2 * p.log H + (4 * n + 2) * d := by
  have h_zero : ∑ k ∈ Icc (-n : ℤ) n, padicValInt p k ≤ 4 * m + p.log H := by
    simpa using sum_padicValInt_Icc_le (c := 0) hp hn (by grw [← hH, abs_zero, ← abs_nonneg c])
  have h_val : ∑ k ∈ twoWindows n c, padicValInt p k ≤ 8 * m + 2 * p.log H := by
    grw [le_of_add_le_left sum_union_inter.le, h_zero, sum_padicValInt_Icc_le hp hn hH]
    omega
  have h_card : #(twoWindows n c) ≤ 4 * n + 2 := by
    grw [card_union_le, card_Icc, card_Icc]
    omega
  grw [sum_add_distrib, sum_const, smul_eq_mul, h_val, h_card]

end PadicHodge.Lift
