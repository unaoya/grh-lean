module

public import AutomorphicTheory.ThetaLift.Weil.Lift
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import New.YoungDiagram.Indices.RowIndices
public import New.YoungDiagram.General.GridMatching
public import New.NumberTheory.Twists.TameCharacters

/-!
# Index sets, signs and parameters of the two grids

At a node `(i, j)`, `GridIndex` has a base block of `r` or `r + 1` indices and
two families of added blocks. The flag `z` chooses `Y` or `Ỹ`, and the offset
`o` shifts the second family. `gridBlockEquiv` numbers the base and tracks the
positions in both families. For `Ỹ`, `gridParam` gives the negatives of the
doubled parameters. At the diagonal nodes, `gridDiagEquiv` matches the signs
with one extra point.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

/-- The index set of the node `(i, j)`. For `z = false` (grid `Y`) it is `D.RowIndex` with `i`
and then `j` blocks of length `t`. For `z = true` (grid `Ỹ`) it is `D.RowIndex ⊕ Unit` with `i`
blocks of length `t + 1` and `j` blocks of length `t - 1`. -/
protected def GridIndex (j : ℕ) : Type := GridNodeIndex D.RowIndex D.t z i j
  deriving Fintype, DecidableEq

/-- The standard node has base `D.RowIndex` and block length `D.t`. -/
lemma gridIndex_eq_gridNodeIndex (j : ℕ) :
    D.GridIndex z i j = GridNodeIndex D.RowIndex D.t z i j :=
  rfl

/-- The numbering of the base index set: `D.basisNumber` on `D.RowIndex`, and `r` for the extra
point of grid `Ỹ`. -/
def gridNumber : ∀ z : Bool, BlockIndex D.RowIndex Unit z.toNat ≃ Fin (D.r + z.toNat)
  | false => D.basisNumber
  | true => (D.basisNumber.sumCongr finOneEquiv.symm).trans finSumFinEquiv

/-- The standard grid base is numbered from `D.basisNumber` and appends the extra point. -/
lemma gridNumber_eq_gridBaseNumber (z : Bool) :
    D.gridNumber z = gridBaseNumber D.basisNumber z := by
  cases z <;> rfl

/-- The recursive splitting of the index set of the node `(i, j)` into blocks. An index becomes either a
base number or a pair `(l, b)` of a block of the first or second kind and a position in that block.
At the node `(0, 0)` the base number is the one under `D.gridNumber z`; at higher nodes each added block is
listed by its block index and its position within the block. -/
def gridBlockEquiv {z : Bool} {i : ℕ} : D.GridIndex z i j ≃
    (Fin (D.r + z.toNat) ⊕ Fin i × Fin (D.t + z.toNat)) ⊕ Fin j × Fin (D.t - z.toNat) :=
  gridBlockEquivAt D.basisNumber D.t z i j

/-- At a standard node, the block decomposition uses the numbering `D.basisNumber`. -/
lemma gridBlockEquiv_eq_gridBlockEquivAt {z : Bool} {i : ℕ} :
    D.gridBlockEquiv (z := z) (i := i) (j := j) =
      gridBlockEquivAt D.basisNumber D.t z i j :=
  rfl

/-- The signs at the node `(i, j)` with offset `o`; the grids are the case `o = 0`, the triangles
the case `i = 0`. The base index with number `n` has the sign `entrySign o j (n + 1 - k)`, and the
added blocks have the sign `+1`. -/
def gridSigns (j : ℕ) (x : D.GridIndex z i j) : ℤˣ :=
  gridSignsOnBlocks D.k o j (D.gridBlockEquiv x)

/-- The signs at a standard node are those of its block positions. -/
lemma gridSigns_eq_gridSignsOnBlocks (j : ℕ) (x : D.GridIndex z i j) :
    D.gridSigns z o i j x = gridSignsOnBlocks D.k o j (D.gridBlockEquiv x) :=
  rfl

/-- The doubled parameter at the node `(i, j)` with offset `o` and the infinite place `τ`: an
integer vector on the index set (`HCParam`). For `o = 0` it is twice the
parameter of `Y^i_j` if `z = false`, and minus twice the parameter of `Ỹ^j_i` if `z = true`; see
`gridParam_false` and `neg_gridParam_true`. A block of length `s` centred at `c` has the doubled
entries `2c + s - 1, 2c + s - 3, …, 2c - s + 1`. -/
def gridParam (j : ℕ) (τ : D.Φ) : HCParam (D.gridSigns z o i j) := fun x : D.GridIndex z i j ↦
  let y : ℤ := (D.gridBlockEquiv x).elim
    (Sum.elim (fun n : Fin (D.r + z.toNat) ↦ 2 * D.targetParameter τ n.val)
      fun (l, b) ↦ 2 * D.liftWeight (l + 1) τ + D.t - 1 - 2 * b)
    fun (l, b) ↦ D.t - 1 - 2 * (D.liftWeight (l + 1 + o) τ + z.toNat) - 2 * b
  bif z then y + 1 else if (j + i) % 2 = 1 then y - 1 else y

/-- The standard doubled grid parameter takes the target parameter and lift weights at `τ`. -/
lemma gridParam_eq_gridParameterOnBlocks (j : ℕ) (τ : D.Φ) (x : D.GridIndex z i j) :
    D.gridParam z o i j τ x =
      gridParameterOnBlocks D.t o z (D.targetParameter τ) (fun l ↦ D.liftWeight l τ)
        (D.gridBlockEquiv x) :=
  rfl

/-- Grid `Y`: `D.gridParam false o i j τ` is twice `D.targetParameter τ` on the base, with blocks of
length `t` centred at `w_l` (`1 ≤ l ≤ i`) and at `-w_(o+l)` (`1 ≤ l ≤ j`). All entries are lowered
by `1` if `i + j` is odd. -/
lemma gridParam_false (x : D.GridIndex false i j) :
    D.gridParam false o i j τ x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + false.toNat) ↦ 2 * D.targetParameter τ n.val)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + D.t - 1 - 2 * b : ℤ))
        (fun (l, b) ↦ (-2 * D.liftWeight (l + 1 + o) τ + D.t - 1 - 2 * b : ℤ)) -
      (if (j + i) % 2 = 1 then 1 else 0) := by
  rw [D.gridParam_eq_gridParameterOnBlocks]
  exact gridParameterOnBlocks_false D.t o (D.targetParameter τ) (fun l ↦ D.liftWeight l τ)
    (D.gridBlockEquiv x)

/-- Grid `Ỹ`: `D.gridParam true o i j τ` is twice `D.targetParameter τ`, plus `1`, on the base, with
blocks of length `t + 1` centred at `w_l` (`1 ≤ l ≤ i`) and blocks of length `t - 1` centred at
`-w_(o+l)` (`1 ≤ l ≤ j`). -/
lemma gridParam_true (x : D.GridIndex true i j) :
    D.gridParam true o i j τ x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + true.toNat) ↦ 2 * D.targetParameter τ n.val + 1)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + (D.t + 1) - 1 - 2 * b : ℤ))
        fun (l, b) ↦ (-2 * D.liftWeight (l + 1 + o) τ + (D.t - 1) - 1 - 2 * b : ℤ) := by
  rw [D.gridParam_eq_gridParameterOnBlocks]
  exact gridParameterOnBlocks_true D.t o (D.targetParameter τ) (fun l ↦ D.liftWeight l τ)
    (D.gridBlockEquiv x)

/-- The doubled parameter of `Ỹ^j_i` is minus `gridParam true 0 i j`, entry by entry: minus twice
`D.targetParameter τ`, minus `1`, on the base, and rising blocks of length `t + 1` centred at `-w_l`
(`1 ≤ l ≤ i`) and of length `t - 1` centred at `w_l` (`1 ≤ l ≤ j`). -/
lemma neg_gridParam_true (x : D.GridIndex true i j) :
    (-D.gridParam true 0 i j τ) x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + true.toNat) ↦ -(2 * D.targetParameter τ n.val) - 1)
          fun (l, b) ↦ (-2 * D.liftWeight (l + 1) τ - (D.t + 1) + 1 + 2 * b : ℤ))
        fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ - (D.t - 1) + 1 + 2 * b : ℤ) := by
  rw [Pi.neg_apply, gridParam_true]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- The signs of the space `Y_j` on its index type `D.Y j` (`D.RowIndex` and `j` blocks of length
`t`), which is the node `(0, j)` of grid `Y` with offset `0`. -/
def signsY (j : ℕ) : D.Y j → ℤˣ := D.gridSigns false 0 0 j

/-- Twice the parameter of the space `Y_j` at each infinite place, on the index type `D.Y j`
(`D.RowIndex` and `j` blocks of length `t`): the node `(0, j)` of grid `Y` with offset `0`. -/
def paramY (j : ℕ) : D.Φ → D.Y j → ℤ := D.gridParam false 0 0 j

variable {z o i}

/-- A step between two nodes inserts the block of a centre `±w_{l+1}`, and each of the two nodes has
a weight: if its index type `n` has cardinality `N`, the weight at `τ` is `⌊N/2⌋ - w_{l+1}(τ)` for
`c = true` and `⌈N/2⌉ - w_{l+1}(τ)` for `c = false`. The ceiling is written `(N + 1) / 2`. -/
def gridWeight (c : Bool) (l : ℕ) (n : Type) [Fintype n] (τ : D.Φ) : ℤ :=
  (((Fintype.card n + (!c).toNat) / 2 : ℕ) - D.liftWeight (l + 1) τ : ℤ)

/-- The standard step weight takes the node rank and the weight of lift `l + 1` at `τ`. -/
lemma gridWeight_eq_gridWeightAt (c : Bool) (l : ℕ) (n : Type) [Fintype n] (τ : D.Φ) :
    D.gridWeight c l n τ = gridWeightAt c (Fintype.card n) (D.liftWeight (l + 1) τ) :=
  rfl

/-- The product over the infinite places of the field `D.E` of the chosen joint harmonic
polynomials (`ThetaLift.jointHarmonic`) for the nodes `(a, b)` and `(i, j)` of grid `z` with offset `o`.
The weights are `D.gridWeight c l`, where `l` gives the centre `±w_{l+1}` of the step and `c` the
rounding. The parameters are negated (`negIf`) if `d` is true, as for the step from `(i, j)` to
`(i + 1, j)`. -/
def gridHarmonic (o : ℕ) (d c : Bool) (l : ℕ) (z : Bool) (a b i j : ℕ) :
    MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z i j × D.GridIndex z a b) ℂ :=
  jointHarmonic (D.gridWeight c l (D.GridIndex z a b)) (D.gridWeight c l (D.GridIndex z i j))
    (negIf d (D.gridParam z o a b)) (negIf d (D.gridParam z o i j)) (D.gridSigns z o a b)
    (D.gridSigns z o i j)

/-! ### Ranks and numbers of negative signs -/

/-- The node `(i, j)` has rank `r + i t + j t` in grid `Y`, and `r + 1 + i (t + 1) + j (t - 1)` in
grid `Ỹ`, where it is the space `Ỹ^j_i`. -/
lemma card_gridIndex : Fintype.card (D.GridIndex z i j) =
    D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat) := by
  calc
    Fintype.card (D.GridIndex z i j) = Fintype.card (GridNodeIndex D.RowIndex D.t z i j) :=
      Fintype.card_congr (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j))
    _ = _ := by rw [card_gridNodeIndex, D.card_rowIndex]

/-- The negative signs of the node `(i, j)` with offset `o` all lie on the base, so their number
is that of the `n < r + z` with `entrySign o j (n + 1 - k) = -1`. -/
lemma negCount_gridSigns_eq_sum : negCount (D.gridSigns z o i j) =
    ∑ n ∈ range (D.r + z.toNat), (if (entrySign o j (n + 1 - D.k) = -1) then 1 else 0) := by
  rw [negCount, Fintype.card_subtype, card_filter, ← D.gridBlockEquiv.symm.sum_comp, sum_range]
  -- the added blocks have the sign `+1` and contribute nothing
  simp [gridSigns, gridSignsOnBlocks, -sum_boole]
  rfl

/-- With offset `0`, the node `(i, j)` has `⌊(m - j)/2⌋` negative signs in grid `Y` and
`⌊(m - j + 1)/2⌋` in grid `Ỹ` (the space `Ỹ^j_i`), where `m - j` is truncated at `0`. -/
lemma negCount_gridSigns (z : Bool) (i j : ℕ) :
    negCount (D.gridSigns z 0 i j) = (D.m - j + z.toNat) / 2 := by
  -- `entrySign 0 j a = -1` exactly for `a = j + 1, j + 3, …`
  have h_count (N : ℕ) : ∑ n ∈ range N, (if entrySign 0 j (n + 1 - D.k) = -1 then 1 else 0) =
      (N + 1 - D.k - j) / 2 := by
    induction N with
    | zero => grind [sum_range_zero]
    | succ N ih => grind [entrySign_eq_ite, units_ne_neg_self, sum_range_succ]
  rw [negCount_gridSigns_eq_sum, h_count]
  grind [Bool, D.r_add_one]

/-- With offset `0`, the signs of grid `Ỹ` at the node `(0, 0)` are those of `D.Y 0` (`D.signsY 0`),
with the sign `+1` at the extra point. -/
lemma gridSigns_true_zero : D.gridSigns true 0 0 0 = Sum.elim (D.signsY 0) 1 := by
  ext1 (x | x)
  · rfl
  · -- the extra point has the number `r`, and `r + 1 - k = m` is even
    change entrySign 0 0 (D.r + (finOneEquiv.symm x : ℕ) + 1 - D.k) = 1
    simp [entrySign_eq_ite, show (D.r + 1 - D.k) % 2 = 0 by grind]

/-- Number the base, the horizontal blocks and the vertical blocks consecutively.
Within each block, list its indices in increasing order of their positions. -/
def gridIndexNumber (z : Bool) (i j : ℕ) : D.GridIndex z i j ≃
    Fin ((D.r + z.toNat + i * (D.t + z.toNat)) + j * (D.t - z.toNat)) :=
  gridIndexNumberAt D.basisNumber D.t z i j

/-- The consecutive numbering of the standard node uses the initial numbering `D.basisNumber`. -/
lemma gridIndexNumber_eq_gridIndexNumberAt (z : Bool) (i j : ℕ) :
    D.gridIndexNumber z i j = gridIndexNumberAt D.basisNumber D.t z i j :=
  rfl

/-- The two diagonal index types have the same cardinality after adjoining the extra point. -/
lemma diagonalSigns_card (j : ℕ) :
    Fintype.card (D.GridIndex true j j) = Fintype.card (D.GridIndex false j j ⊕ Unit) := by
  have h_blocks : j * (D.t + 1) + j * (D.t - 1) = j * D.t + j * D.t := by
    zify [D.t_odd.pos]
    ring
  simp only [card_sum, card_unit, card_gridIndex, Bool.toNat_true, Bool.toNat_false, add_zero,
    tsub_zero]
  omega

/-- The extra sign balances the number of negative signs in the two diagonal grids. -/
lemma diagonalSigns_negCount (j : ℕ) :
    negCount (D.gridSigns true 0 j j) =
      negCount (Sum.elim (D.gridSigns false 0 j j) fun _ : Unit ↦ (-1) ^ min j D.m) := by
  have h_extra : negCount (fun _ : Unit ↦ (-1) ^ min j D.m) = min j D.m % 2 := by
    rcases Nat.even_or_odd (min j D.m) with h_even | h_odd
    · simp [negCount, h_even.neg_one_pow, Nat.even_iff.1 h_even]
    · simp [negCount, h_odd.neg_one_pow, Nat.odd_iff.1 h_odd]
  rw [negCount_sumElim, negCount_gridSigns, negCount_gridSigns, h_extra]
  grind

/-- Match the diagonal indices of each sign in their increasing grid order. -/
def orderedDiagonalMatching (j : ℕ) : D.GridIndex true j j ≃ D.GridIndex false j j ⊕ Unit :=
  orderedSignMatching (D.gridIndexNumber true j j)
    (gridBaseNumber (D.gridIndexNumber false j j) true)
    (D.diagonalSigns_card j) (D.diagonalSigns_negCount j)

/-- The standard diagonal matching uses the consecutive grid numberings, with the extra
point numbered last on the smaller grid. -/
lemma orderedDiagonalMatching_eq_orderedSignMatching (j : ℕ) :
    D.orderedDiagonalMatching j = orderedSignMatching (D.gridIndexNumber true j j)
      (gridBaseNumber (D.gridIndexNumber false j j) true)
      (D.diagonalSigns_card j) (D.diagonalSigns_negCount j) :=
  rfl

/-- The sign of the extra index in the diagonal matching is `(-1) ^ min j D.m`. -/
lemma orderedDiagonalMatching_spec (j : ℕ) :
    Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ min j D.m) ∘
      D.orderedDiagonalMatching j = D.gridSigns true 0 j j :=
  orderedSignMatching_spec (D.gridIndexNumber true j j)
    (gridBaseNumber (D.gridIndexNumber false j j) true)
    (D.diagonalSigns_card j) (D.diagonalSigns_negCount j)

/-- A bijection from the index set of `Y` at `(j, j)` plus one point to that of `Ỹ`. It is the
identity for `j = 0`. For `j > 0` it matches each sign fiber in increasing order. -/
def gridDiagEquiv : ∀ j : ℕ, D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j :=
  gridDiagonalEquivAt D.t D.orderedDiagonalMatching

/-- The standard diagonal equivalence uses the signs matched by `D.orderedDiagonalMatching`. -/
lemma gridDiagEquiv_eq_gridDiagonalEquivAt (j : ℕ) :
    D.gridDiagEquiv j = gridDiagonalEquivAt D.t D.orderedDiagonalMatching j :=
  rfl

/-- For `j ≤ m` and offset `0`, the signs of `Ỹ` at `(j, j)` are, through `D.gridDiagEquiv j`,
those of `Y` together with the sign `(-1)^j` at the extra point. -/
lemma sumElim_gridSigns_comp_gridDiagEquiv_symm (hj : j ≤ D.m) :
    Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ j) ∘ (D.gridDiagEquiv j).symm =
      D.gridSigns true 0 j j := by
  cases j with
  | zero => exact D.gridSigns_true_zero.symm
  | succ j =>
    have h_match : D.gridDiagEquiv (j + 1) = (D.orderedDiagonalMatching (j + 1)).symm := rfl
    rw [h_match, Equiv.symm_symm]
    simpa only [min_eq_left hj] using (D.orderedDiagonalMatching_spec (j + 1))

end Nodes

end New.Data

end
