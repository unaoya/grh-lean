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

local grind_pattern New.Data.liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-- At an infinite place `τ`, let `ν` number the indices `D.GridIndex z 0 0` of the node `(0, 0)` of
the grid `Y` (`z = false`) or `Ỹ`, sending an index `y` to `i = ν y`. Assume its doubled parameter
`D.gridParam z 0 0 0 τ y` is `2 (D.targetParameter τ i) + z.toNat`. Assume its sign
`D.gridSigns z 0 0 0 y` is `entrySign 0 0 (i + 1 - k)`: `+` on the first `k - 1` entries (the near
entries, `i + 1 < k`; `k = D.k` is the rank of the source) and alternating on the others. Let `L` be
`2 (D.targetParameter τ i) + z.toNat` minus twice the weight of the lowest `K`-type at `y`, and let
`N = D.r + z.toNat` be the number of indices. Then `|L| ≤ N`. At a near entry,
`L + N = N + min N k - 1 - 2 i - (N - k) % 2`. -/
lemma New.Data.abs_targetParameter_sub_lowestKType_le_and_eq {P : Parameters} (D : Data P)
    {z : Bool} {τ : D.Φ} {ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat)}
    (h_entry : ∀ x : D.GridIndex z 0 0,
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat)
    (y : D.GridIndex z 0 0) :
    let L : ℤ := 2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N : ℕ := D.r + z.toNat
    |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) := by
  -- `L` counts the entries below entry `ν y` minus those above, with the opposite count for the
  -- entries of the opposite sign. Induction on `N` computes it: a far entry lies below every near
  -- one, as `D.liftWeight 0 τ` is large against the gap, and far signs alternate.
  intro L N
  let count (a i : ℕ) : ℤ :=
    (if D.targetParameter τ i < D.targetParameter τ a then 1
      else if D.targetParameter τ a < D.targetParameter τ i then -1 else 0) *
    (if (i + 1 - D.k) % 2 = (a + 1 - D.k) % 2 then 1 else -1)
  have h_sq_le : D.gap ^ 2 ≤ D.liftWeight 0 τ := D.nat_le_of_hasLogBound
  have h_count (M a : ℕ) : |∑ i ∈ Finset.range M, count a i| ≤ M ∧ (a + 1 < D.k →
      ∑ i ∈ Finset.range M, count a i + M = ↑(M + M ⊓ D.k - 1 - 2 * a - (M - D.k) % 2)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      grind (splits := 20) [targetParameter_eq]
  -- `entrySign 0 0 i` depends only on the parity of `i`
  have h_sign (i i' : ℕ) : entrySign 0 0 i = entrySign 0 0 i' ↔ i % 2 = i' % 2 := by
    have h_ne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [entrySign_eq_ite, entrySign_eq_ite]
    grind
  have h_L : L = ∑ i ∈ Finset.range N, count (ν y) i := by
    simp only [L, two_mul_lowestKType (hasGap_gridParam ..), twoRho, Finset.card_filter,
      reindex_equiv ν.symm, h_entry, ν.apply_symm_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp only [ne_eq, h_sign]
    rw [← Fin.sum_univ_eq_sum_range, sub_sub_eq_add_sub, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by grind
  rw [h_L]
  exact h_count N (ν y)

/-- Let `D` be admissible data for the fixed parameters `P`. The parameter of the object `Y₀`
(`z = false`), of rank `D.r`, and minus that of `Ỹ^0_0 = Y₀ ⊕ E ẽ` (`z = true`, one more index),
whose doubles are `D.gridParam z 0 0 0 τ` (offset `0` at the node `(0, 0)`, lift number `0`), are
steep: for one numbering `e` of their indices, at every infinite place `τ`, the sign is `+` and the
weight of the lowest `K`-type is `0` on the block `D.InitIndex 0` of the basis indices of `X₀`
other than the last. On the other `2 ϱ + 2` (and for `Ỹ^0_0` one more) indices, `ϱ = D.ϱ` being the
number of hyperbolic planes of `Y₀`, the signs alternate and the weight decreases strictly within
`[-3 B, -B]`, where `B = D.liftWeight 0 τ` is the weight `κ + Δ / 2` for the weight `κ` and gap
`Δ` of the data. -/
noncomputable def New.Data.steepNumbering {P : Parameters} (D : Data P) (z : Bool) :
    D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0 :=
  splitNumbering (D.gridNumber z) (by grind [n])

/-- The standard steep numbering splits the consecutive grid numbering into its two blocks. -/
lemma New.Data.steepNumbering_eq_splitNumbering {P : Parameters} (D : Data P) (z : Bool)
    (h : (D.n 0 - 1) + (2 * D.ϱ + 2 + z.toNat) = D.r + z.toNat) :
    D.steepNumbering z = splitNumbering (D.gridNumber z) h :=
  rfl

/-- The initial-index branch of the steep numbering retains the number of its index. -/
lemma New.Data.gridNumber_steepNumbering_inl {P : Parameters} (D : Data P) (z : Bool)
    (x : D.InitIndex 0) : (D.gridNumber z (D.steepNumbering z (.inl x)) : ℕ) = x := by
  let ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat) := D.gridNumber z
  let i : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) := .inl x
  exact congrArg Fin.val (ν.apply_symm_apply (finCongr (by grind [n]) (finSumFinEquiv i)))

/-- The alternating branch of the steep numbering is offset by the size of the initial block. -/
lemma New.Data.gridNumber_steepNumbering_inr {P : Parameters} (D : Data P) (z : Bool)
    (i : Fin (2 * D.ϱ + 2 + z.toNat)) :
    (D.gridNumber z (D.steepNumbering z (.inr i)) : ℕ) = D.n 0 - 1 + i := by
  let ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat) := D.gridNumber z
  let j : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) := .inr i
  exact congrArg Fin.val (ν.apply_symm_apply (finCongr (by grind [n]) (finSumFinEquiv j)))

/-- The steep numbering works at every infinite place. -/
lemma New.Data.steepNumbering_spec {P : Parameters} (D : Data P) (z : Bool) :
    ∀ τ : D.Φ,
      DiscreteSeries.IsSteep (D.gridParam z 0 0 0 τ) (D.liftWeight 0 τ) (D.steepNumbering z) := by
  intro τ
  -- Number the indices by `ν`. By `two_mul_lowestKType`, `2 * lowestKType` is the doubled parameter
  -- minus a signed count `L` of the entries below and above. The size of `L` is at most the number
  -- `N` of indices, small against the gaps of the far entries, and `L` cancels the doubled
  -- parameter on the first `k - 1` (near) entries.
  let ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat) := D.gridNumber z
  generalize h_e : D.steepNumbering z = e
  have he_inl (x : D.InitIndex 0) : (ν (e (.inl x)) : ℕ) = x := by
    rw [← h_e]
    exact D.gridNumber_steepNumbering_inl z x
  have he_inr (i : Fin (2 * D.ϱ + 2 + z.toNat)) : (ν (e (.inr i)) : ℕ) = D.n 0 - 1 + i := by
    rw [← h_e]
    exact D.gridNumber_steepNumbering_inr z i
  clear h_e
  have h_rank := D.n_apply_zero
  have h_entry (x : D.GridIndex z 0 0) :
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat := by
    cases z <;> aesop (add simp [gridSigns, gridSignsOnBlocks, gridParam, gridNumber])
  -- The far entries of `D.targetParameter τ` are `Δ / 2 - κ_j` with `j ≤ Δ`, and `κ_j` lies between
  -- `B = D.liftWeight 0 τ` and `D.liftWeight D.gap τ ≤ 2 * B`.
  have h_sq_le : D.gap ^ 2 ≤ D.liftWeight 0 τ := D.nat_le_of_hasLogBound
  have h_far : D.liftWeight D.gap τ ≤ 2 * D.liftWeight 0 τ := by grind
  have h_count (y : D.GridIndex z 0 0) :
      let L : ℤ :=
        2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
      let N : ℕ := D.r + z.toNat
      |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) :=
    D.abs_targetParameter_sub_lowestKType_le_and_eq h_entry y
  -- The signs come from `h_entry`. Then `h_count` gives `lowestKType = 0` on the near entries, and
  -- on the far entries `lowestKType` strictly decreasing and within `[-3 * B, -B]`.
  refine ⟨fun x ↦ ?_, fun i ↦ ?_, fun x ↦ ?_, fun i i' h_lt ↦ ?_, fun i ↦ ?_⟩
  · grind [entrySign_eq_ite]
  · rw [neg_one_pow_eq_ite]
    grind [entrySign_eq_ite]
  · grind [targetParameter_eq, Bool]
  · grind [targetParameter_eq, Bool]
  · have h_mem : -(3 * D.liftWeight 0 τ : ℤ) ≤ (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ∧
        (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ≤ -(D.liftWeight 0 τ : ℤ) := by
      grind [targetParameter_eq, Bool]
    rw [Set.mem_Icc, neg_mul]
    exact_mod_cast h_mem

end SteepParameters
