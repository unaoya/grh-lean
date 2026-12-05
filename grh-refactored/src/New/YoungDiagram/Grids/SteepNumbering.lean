module

public import New.YoungDiagram.Grids.Parameters
public import Representations.DiscreteSeries.SteepParameters
public import New.YoungDiagram.Indices.RowIndices
public import New.YoungDiagram.Indices.LiftRanks
public import New.NumberTheory.Twists.TameCharacters

/-!
# Steep numbering of the grid parameters

A common numbering of the base indices makes the parameters of Y₀ and Ỹ^0_0 steep.
The lowest K-type vanishes on the near block and is strictly decreasing on the far block,
where the signs alternate and the weights lie in [-3B, -B].
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

section SteepParameters

namespace DiscreteSeries

/-- For a decreasing parameter with alternating signs after the initial block, the correction
to twice the lowest K-type is a signed count. On the initial block this count has the given
closed form. -/
lemma abs_parameter_sub_two_mul_lowestKType_le_and_eq
    {I : Type} [Fintype I] {N k gap : ℕ} {signs : I → ℤˣ} {param : HCParam signs}
    (number : I ≃ Fin N) (target : ℕ → ℤ) (shift : ℤ)
    (h_gap : param.HasGap gap) (h_decreasing : StrictAnti target)
    (h_entry : ∀ x : I, signs x = New.Data.entrySign 0 0 (number x + 1 - k) ∧
      param x = 2 * target (number x) + shift) (y : I) :
    let L : ℤ := 2 * target (number y) + shift - 2 * param.lowestKType y
    |L| ≤ N ∧ (number y + 1 < k →
      L + N = ↑(N + N ⊓ k - 1 - 2 * number y - (N - k) % 2)) := by
  -- Strict decrease lets us count entries below and above by their indices.
  intro L
  let count (a i : ℕ) : ℤ :=
    (if a < i then 1 else if i < a then -1 else 0) *
      (if (i + 1 - k) % 2 = (a + 1 - k) % 2 then 1 else -1)
  have h_count (M a : ℕ) : |∑ i ∈ Finset.range M, count a i| ≤ M ∧ (a + 1 < k →
      ∑ i ∈ Finset.range M, count a i + M = ↑(M + M ⊓ k - 1 - 2 * a - (M - k) % 2)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      refine ⟨?_, ?_⟩
      · have h_term : |count a M| ≤ (1 : ℤ) := by
          simp only [count]
          split_ifs <;> decide
        exact (abs_add_le _ _).trans (add_le_add ih.1 h_term)
      · intro h_near
        have h_prev := ih.2 h_near
        have h_zero : a + 1 - k = 0 := by omega
        have h_term : count a M = (if a < M then 1 else if M < a then -1 else 0) *
            (if (M + 1 - k) % 2 = 0 then 1 else -1) := by
          simp only [count, h_zero, Nat.zero_mod]
        rw [h_term, Nat.cast_succ]
        by_cases h_before : M + 1 ≤ k
        · have h_M : M ≤ k := by omega
          rw [min_eq_left h_M, Nat.sub_eq_zero_of_le h_M, Nat.zero_mod] at h_prev
          rw [min_eq_left h_before, Nat.sub_eq_zero_of_le h_before, Nat.zero_mod]
          split_ifs <;> omega
        · have h_M : k ≤ M := by omega
          have h_step : M + 1 - k = M - k + 1 := by omega
          rw [min_eq_right h_M] at h_prev
          rw [min_eq_right (h_M.trans (Nat.le_succ M)), h_step]
          split_ifs <;> omega
  -- `New.Data.entrySign 0 0 i` depends only on the parity of `i`
  have h_sign (i i' : ℕ) : New.Data.entrySign 0 0 i = New.Data.entrySign 0 0 i' ↔ i % 2 = i' % 2 := by
    have h_ne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [New.Data.entrySign_eq_ite, New.Data.entrySign_eq_ite]
    grind
  have h_L : L = ∑ i ∈ Finset.range N, count (number y) i := by
    simp only [L, two_mul_lowestKType h_gap, twoRho, Finset.card_filter,
      reindex_equiv number.symm, h_entry, number.apply_symm_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp only [ne_eq, h_sign]
    rw [← Fin.sum_univ_eq_sum_range, sub_sub_eq_add_sub, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_lower : target i <
        target (number y) ↔ (number y : ℕ) < i :=
      h_decreasing.lt_iff_gt
    have h_upper : target (number y) <
        target i ↔ (i : ℕ) < number y :=
      h_decreasing.lt_iff_gt
    simp only [count]
    grind
  rw [h_L]
  exact h_count N (number y)

/-- Reading the number after splitting recovers the original position in the two intervals. -/
lemma val_splitNumbering {I : Type*} {a b r : ℕ} (number : I ≃ Fin r)
    (h : a + b = r) (i : Fin a ⊕ Fin b) :
    (number (splitNumbering number h i) : ℕ) = (finSumFinEquiv i : ℕ) :=
  congrArg Fin.val (number.apply_symm_apply (finCongr h (finSumFinEquiv i)))

/-- The near entries have trivial lowest K-type. On the remaining entries the
signed count is smaller than the gap, so the lowest K-type is strictly decreasing
and lies in the prescribed weight interval. Rewritten from
`New.Data.steepNumbering_spec`. -/
lemma isSteep_splitNumbering {I : Type} [Fintype I] [DecidableEq I]
    {a N k weight halfGap planes : ℕ} {signs : I → ℤˣ} {param : HCParam signs}
    (z : Bool) (ν : I ≃ Fin N) (h_size : a + (2 * planes + 2 + z.toNat) = N)
    (h_initial : a + 1 = k) (h_even : Even k) (h_rank_gap : N < 2 * halfGap)
    (h_half_gap : k < halfGap)
    (h_far : liftWeightAt weight halfGap (2 * halfGap) ≤ 2 * liftWeightAt weight halfGap 0)
    (h_gap : param.HasGap (2 * halfGap))
    (h_entry : ∀ x : I, signs x = New.Data.entrySign 0 0 (ν x + 1 - k) ∧
      param x = 2 * targetParameterAt k weight halfGap (ν x) + z.toNat) :
    IsSteep param (liftWeightAt weight halfGap 0) (splitNumbering ν h_size) := by
  let e : Fin a ⊕ Fin (2 * planes + 2 + z.toNat) ≃ I := splitNumbering ν h_size
  have he_inl (x : Fin a) : (ν (e (.inl x)) : ℕ) = x :=
    val_splitNumbering ν h_size (.inl x)
  have he_inr (i : Fin (2 * planes + 2 + z.toNat)) : (ν (e (.inr i)) : ℕ) = a + i :=
    val_splitNumbering ν h_size (.inr i)
  have hkN : k ≤ N := by omega
  have h_tail_count : N - k = 2 * planes + 1 + z.toNat := by omega
  have h_parity : (N - k) % 2 + z.toNat = 1 := by
    rw [h_tail_count]
    cases z <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  have h_shift : z.toNat ≤ 1 := by cases z <;> decide
  have h_tail (i : Fin (2 * planes + 2 + z.toNat)) :
      targetParameterAt k weight halfGap (ν (e (.inr i))) =
        halfGap - liftWeightAt weight halfGap (i + 1) := by
    have h_index : a + (i : ℕ) + 2 - k = i + 1 := by omega
    have h_far_index : ¬a + (i : ℕ) + 1 < k := by omega
    rw [targetParameterAt_eq, he_inr, ite_eq_right h_far_index, h_index]
  have h_count := abs_parameter_sub_two_mul_lowestKType_le_and_eq ν
    (targetParameterAt k weight halfGap) z.toNat h_gap
    (strictAnti_targetParameterAt k weight halfGap h_half_gap) h_entry
  refine ⟨fun x ↦ ?_, fun i ↦ ?_, fun x ↦ ?_, fun i i' h_lt ↦ ?_, fun i ↦ ?_⟩
  · have h_sign := (h_entry (e (.inl x))).1
    rw [h_sign, he_inl, New.Data.entrySign_eq_ite]
    have h_sub : (x : ℕ) + 1 - k = 0 := by have := x.isLt; omega
    simp [h_sub]
  · have h_sign := (h_entry (e (.inr i))).1
    rw [h_sign, he_inr, New.Data.entrySign_eq_ite, neg_one_pow_eq_ite]
    have h_sub : a + (i : ℕ) + 1 - k = i := by omega
    simp only [h_sub, Nat.zero_add, Nat.sub_zero, min_zero, Nat.add_zero, Nat.even_iff]
    split_ifs <;> first | rfl | omega
  · have h_near : (ν (e (.inl x)) : ℕ) + 1 < k := by rw [he_inl]; have := x.isLt; omega
    have h_zero := (h_count (e (.inl x))).2 h_near
    rw [targetParameterAt_eq, ite_eq_left h_near, min_eq_right hkN] at h_zero
    have hk_even := Nat.even_iff.1 h_even
    have h_weight_zero : param.lowestKType (e (.inl x)) = 0 := by omega
    exact h_weight_zero
  · have h_step : liftWeightAt weight halfGap ((i : ℕ) + 1) + 2 * halfGap ≤
        liftWeightAt weight halfGap ((i' : ℕ) + 1) := by
      simpa only [one_mul] using
        liftWeightAt_add_mul_gap_le weight halfGap
          (a := (i : ℕ) + 1) (b := (i' : ℕ) + 1) (c := 1) (by omega)
    have h_i := (h_count (e (.inr i))).1
    have h_i' := (h_count (e (.inr i'))).1
    rw [h_tail i, abs_le] at h_i
    rw [h_tail i', abs_le] at h_i'
    have h_compare : param.lowestKType (e (.inr i')) < param.lowestKType (e (.inr i)) := by omega
    exact h_compare
  · have hi : (i : ℕ) + 1 < 2 * halfGap := by have := i.isLt; omega
    have h_lower : liftWeightAt weight halfGap 0 + 2 * halfGap ≤
        liftWeightAt weight halfGap (i + 1) := by
      simpa only [Nat.zero_add, one_mul] using liftWeightAt_add_mul_gap_le weight halfGap
        (a := 0) (b := (i : ℕ) + 1) (c := 1) (by omega)
    have h_upper := liftWeightAt_add_gap_le weight halfGap ((i : ℕ) + 1) (2 * halfGap) hi
    have h_weight_le : liftWeightAt weight halfGap (i + 1) ≤ 2 * liftWeightAt weight halfGap 0 :=
      (Nat.le_add_right _ _).trans (h_upper.trans h_far)
    have h_i := (h_count (e (.inr i))).1
    rw [h_tail i, abs_le] at h_i
    have h_mem : -(3 * liftWeightAt weight halfGap 0 : ℤ) ≤ param.lowestKType (e (.inr i)) ∧
        param.lowestKType (e (.inr i)) ≤ -(liftWeightAt weight halfGap 0 : ℤ) := by omega
    rw [Set.mem_Icc, neg_mul]
    exact_mod_cast h_mem

/-- The initial grid node is steep for the numbering split at the end of its near block. -/
lemma isSteep_gridParamAt_origin {I : Type} [Fintype I] [DecidableEq I]
    {r a k t weight halfGap planes : ℕ} (z : Bool) (number : I ≃ Fin r)
    (h_size : a + (2 * planes + 2 + z.toNat) = r + z.toNat)
    (h_initial : a + 1 = k) (h_even : Even k) (h_rank_gap : r + z.toNat < 2 * halfGap)
    (h_sizes : k + t + 1 ≤ halfGap) (h_r : Odd r) (h_t : Odd t)
    (h_weight : 2 * (2 * halfGap) ≤ liftWeightAt weight halfGap 1)
    (h_square : (2 * halfGap) ^ 2 ≤ liftWeightAt weight halfGap 0) :
    let param := toHCParam (gridSignsAt number k t 0 z 0 0)
      (gridParamAt number t 0 z 0 0 (targetParameterAt k weight halfGap)
        (liftWeightAt weight halfGap))
    IsSteep param (liftWeightAt weight halfGap 0)
      (splitNumbering (gridBaseNumber number z) h_size) := by
  intro param
  have h_entry (x : GridNodeIndex I t z 0 0) :
      let p := (gridBaseNumber number z x : ℕ)
      gridSignsAt number k t 0 z 0 0 x = New.Data.entrySign 0 0 (p + 1 - k) ∧
        param x = 2 * targetParameterAt k weight halfGap p + z.toNat := by
    cases z <;> aesop (add simp [param, toHCParam, gridSignsAt, gridSignsOnBlocks, gridParamAt,
      gridParameterOnBlocks, gridBaseNumber])
  have h_weight_eq : liftWeightAt weight halfGap (2 * halfGap) =
      liftWeightAt weight halfGap 0 + (2 * halfGap) ^ 2 := by
    simp only [liftWeightAt, shiftedWeightAt]
    ring
  have h_far : liftWeightAt weight halfGap (2 * halfGap) ≤ 2 * liftWeightAt weight halfGap 0 := by
    rw [h_weight_eq]
    omega
  exact isSteep_splitNumbering z (gridBaseNumber number z) h_size h_initial h_even h_rank_gap
    (by omega) h_far (hasGap_gridParamAt number (by omega) h_sizes h_r h_t h_weight) h_entry

end DiscreteSeries

/-! ## Standard data -/

namespace New.Data

/-- Let `D` be admissible data for the fixed parameters `P`. The parameter of the object `Y₀`
(`z = false`), of rank `D.r`, and minus that of `Ỹ^0_0 = Y₀ ⊕ E ẽ` (`z = true`, one more index),
whose doubles are `D.gridParam z 0 0 0 τ` (offset `0` at the node `(0, 0)`, lift number `0`), are
steep: for one numbering `e` of their indices, at every infinite place `τ`, the sign is `+` and the
weight of the lowest `K`-type is `0` on the block `D.InitIndex 0` of the basis indices of `X₀`
other than the last. On the other `2 ϱ + 2` (and for `Ỹ^0_0` one more) indices, `ϱ = D.ϱ` being the
number of hyperbolic planes of `Y₀`, the signs alternate and the weight decreases strictly within
`[-3 B, -B]`, where `B = D.liftWeight 0 τ` is the weight `κ + Δ / 2` for the weight `κ` and gap
`Δ` of the data. -/
noncomputable def steepNumbering {P : Parameters} (D : Data P) (z : Bool) :
    D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0 :=
  splitNumbering (gridBaseNumber D.basisNumber z) (by grind [D.n_apply_zero])

private lemma gridBaseRank_lt_gap {P : Parameters} (D : Data P) (z : Bool) :
    D.r + z.toNat < 2 * D.halfGap := by
  have := D.r_add_one
  have := D.k_add_t_add_one_le_halfGap
  have := D.hundred_mul_m_le_k
  cases z <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

/-- The steep numbering works at every infinite place. -/
lemma steepNumbering_spec {P : Parameters} (D : Data P) (z : Bool) :
    ∀ τ : D.Φ, DiscreteSeries.IsSteep (D.gridParam z 0 0 0 τ) (D.liftWeight 0 τ) (D.steepNumbering z) := fun τ ↦
  isSteep_gridParamAt_origin (t := D.t) (weight := D.weight τ)
    z D.basisNumber (by grind [D.n_apply_zero])
    (by have := D.k_pos; rw [D.n_apply_zero]; omega) D.k_even (D.gridBaseRank_lt_gap z)
    D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 τ)
    (D.nat_le_of_hasLogBound : D.gap ^ 2 ≤ D.liftWeight 0 τ)

end New.Data
