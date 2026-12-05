module

public import AutomorphicTheory.ThetaLift.Weil.Lift
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import New.YoungDiagram.Grids.CornerCounts
public import New.YoungDiagram.Indices.RowIndices
public import Representations.DiscreteSeries.YoungDiagram.General.GridMatching
public import New.NumberTheory.Twists.TameCharacters

/-!
# Index sets, signs and parameters of the two grids

At a node `(i, j)`, `GridIndex` has a base block of `r` or `r + 1` indices and
two families of added blocks. The flag `z` chooses `Y` or `Ỹ`, and the offset
`o` shifts the second family. `gridBlockEquivAt` numbers the base and tracks the
positions in both families. For `Ỹ`, `gridParam` gives the negatives of the
doubled parameters. At the diagonal nodes, `gridDiagEquiv` matches the signs
with one extra point.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace DiscreteSeries

open Fintype Exchange

/-- The larger diagonal node has one more index than the smaller diagonal node.
The two block lengths differ by opposite unit shifts. -/
lemma card_gridNodeIndex_diagonal {I : Type} [Fintype I] {t : ℕ} (ht : 0 < t) (j : ℕ) :
    card (GridNodeIndex I t true j j) = card (GridNodeIndex I t false j j ⊕ Unit) := by
  have h_blocks : j * (t + 1) + j * (t - 1) = j * t + j * t := by
    zify [ht]
    ring
  simp only [card_sum, card_unit, card_gridNodeIndex, Bool.toNat_true, Bool.toNat_false,
    add_zero, tsub_zero]
  omega

/-- The extra sign balances the negative counts of the two diagonal nodes. -/
lemma negCount_gridSignsAt_diagonal {I : Type} [Fintype I] {r k m : ℕ} (number : I ≃ Fin r)
    (h_rank : r + 1 = k + m) (hm : Even m) (t j : ℕ) :
    negCount (gridSignsAt number k t 0 true j j) =
      negCount (Sum.elim (gridSignsAt number k t 0 false j j) fun _ : Unit ↦ (-1) ^ min j m) := by
  have h_extra : negCount (fun _ : Unit ↦ (-1) ^ min j m) = min j m % 2 := by
    rcases Nat.even_or_odd (min j m) with h_even | h_odd
    · simp [negCount, h_even.neg_one_pow, Nat.even_iff.1 h_even]
    · simp [negCount, h_odd.neg_one_pow, Nat.odd_iff.1 h_odd]
  rw [negCount_sumElim, negCount_gridSignsAt number k t m h_rank, negCount_gridSignsAt number k t m h_rank, h_extra]
  have h_parity := Nat.even_iff.1 hm
  simp only [Bool.toNat_true, Bool.toNat_false, add_zero, Nat.min_def]
  split_ifs <;> omega

/-- Match the signs on each diagonal in the two consecutive grid numberings. -/
def orderedGridDiagonalMatching {I : Type} [Fintype I] {r k t m : ℕ}
    (number : I ≃ Fin r) (h_rank : r + 1 = k + m) (hm : Even m) (ht : 0 < t) (j : ℕ) :
    GridNodeIndex I t true j j ≃ GridNodeIndex I t false j j ⊕ Unit :=
  orderedSignMatching (gridIndexNumberAt number t true j j)
    (gridBaseNumber (gridIndexNumberAt number t false j j) true)
    (card_gridNodeIndex_diagonal ht j) (negCount_gridSignsAt_diagonal number h_rank hm t j)

/-- The matching on a diagonal preserves the grid signs, including the sign of the extra point. -/
lemma orderedGridDiagonalMatching_spec {I : Type} [Fintype I] {r k t m : ℕ}
    (number : I ≃ Fin r) (h_rank : r + 1 = k + m) (hm : Even m) (ht : 0 < t) (j : ℕ) :
    Sum.elim (gridSignsAt number k t 0 false j j) (fun _ : Unit ↦ (-1) ^ min j m) ∘
      orderedGridDiagonalMatching number h_rank hm ht j = gridSignsAt number k t 0 true j j :=
  orderedSignMatching_spec (gridIndexNumberAt number t true j j)
    (gridBaseNumber (gridIndexNumberAt number t false j j) true)
    (card_gridNodeIndex_diagonal ht j) (negCount_gridSignsAt_diagonal number h_rank hm t j)

/-- The extra base index at the origin of the enlarged grid has positive sign
when its rank excess is even. -/
lemma gridSignsAt_true_zero {I : Type} {r k t : ℕ} (number : I ≃ Fin r)
    (h_even : Even (r + 1 - k)) :
    gridSignsAt number k t 0 true 0 0 =
      Sum.elim (gridSignsAt number k t 0 false 0 0) 1 := by
  ext1 (x | x)
  · rfl
  · have h_sign : New.Data.entrySign 0 0 (r + (finOneEquiv.symm x : ℕ) + 1 - k) = 1 := by
      simp [New.Data.entrySign_eq_ite, Nat.even_iff.1 h_even]
    exact h_sign

/-- Up to the last stage, diagonal matching preserves the signs of the small
grid with the additional sign `(-1)^j`. -/
lemma sumElim_gridSignsAt_comp_gridDiagonalEquivAt_symm
    {I : Type} [Fintype I] {r k t m : ℕ} (number : I ≃ Fin r)
    (h_rank : r + 1 = k + m) (hm : Even m) (ht : 0 < t)
    {j : ℕ} (hj : j ≤ m) :
    Sum.elim (gridSignsAt number k t 0 false j j) (fun _ : Unit ↦ (-1) ^ j) ∘
        (gridDiagonalEquivAt t (orderedGridDiagonalMatching number h_rank hm ht) j).symm =
      gridSignsAt number k t 0 true j j := by
  cases j with
  | zero =>
    have h_excess : r + 1 - k = m := by omega
    exact (gridSignsAt_true_zero (t := t) number (h_excess.symm ▸ hm)).symm
  | succ j =>
    simpa only [min_eq_left hj] using!
      (orderedGridDiagonalMatching_spec number h_rank hm ht (j + 1))

end DiscreteSeries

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

/-- The signs at the node `(i, j)` with offset `o`; the grids are the case `o = 0`, the triangles
the case `i = 0`. The base index with number `n` has the sign `entrySign o j (n + 1 - k)`, and the
added blocks have the sign `+1`. -/
def gridSigns (j : ℕ) (x : D.GridIndex z i j) : ℤˣ :=
  gridSignsAt D.basisNumber D.k D.t o z i j x

/-- The doubled parameter at the node `(i, j)` with offset `o` and the infinite place `τ`: an
integer vector on the index set (`HCParam`). For `o = 0` it is twice the
parameter of `Y^i_j` if `z = false`, and minus twice the parameter of `Ỹ^j_i` if `z = true`; see
`gridParameterOnBlocks_false` and `gridParameterOnBlocks_true`. A block of length `s` centred at `c` has the doubled
entries `2c + s - 1, 2c + s - 3, …, 2c - s + 1`. -/
def gridParam (j : ℕ) (τ : D.Φ) : HCParam (D.gridSigns z o i j) :=
  gridParamAt D.basisNumber D.t o z i j (targetParameterAt D.k (D.weight τ) D.halfGap) (fun l ↦ D.liftWeight l τ)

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

/-- With offset `0`, the node `(i, j)` has `⌊(m - j)/2⌋` negative signs in grid `Y` and
`⌊(m - j + 1)/2⌋` in grid `Ỹ` (the space `Ỹ^j_i`), where `m - j` is truncated at `0`. -/
lemma negCount_gridSigns (z : Bool) (i j : ℕ) :
    negCount (D.gridSigns z 0 i j) = (D.m - j + z.toNat) / 2 :=
  negCount_gridSignsAt D.basisNumber D.k D.t D.m D.r_add_one z i j

/-- With offset `0`, the signs of grid `Ỹ` at the node `(0, 0)` are those of `D.Y 0` (`D.signsY 0`),
with the sign `+1` at the extra point. -/
lemma gridSigns_true_zero : D.gridSigns true 0 0 0 = Sum.elim (D.signsY 0) 1 := by
  have h_rank : D.r + 1 - D.k = D.m := by
    have h_size := D.r_add_one
    omega
  exact gridSignsAt_true_zero D.basisNumber (h_rank.symm ▸ D.m_even)

/-- Number the base, the horizontal blocks and the vertical blocks consecutively.
Within each block, list its indices in increasing order of their positions. -/
def gridIndexNumber (z : Bool) (i j : ℕ) : D.GridIndex z i j ≃
    Fin ((D.r + z.toNat + i * (D.t + z.toNat)) + j * (D.t - z.toNat)) :=
  gridIndexNumberAt D.basisNumber D.t z i j

/-- A bijection from the index set of `Y` at `(j, j)` plus one point to that of `Ỹ`. It is the
identity for `j = 0`. For `j > 0` it matches each sign fiber in increasing order. -/
def gridDiagEquiv : ∀ j : ℕ, D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j :=
  gridDiagonalEquivAt D.t (orderedGridDiagonalMatching D.basisNumber D.r_add_one D.m_even D.t_odd.pos)

/-- For `j ≤ m` and offset `0`, the signs of `Ỹ` at `(j, j)` are, through `D.gridDiagEquiv j`,
those of `Y` together with the sign `(-1)^j` at the extra point. -/
lemma sumElim_gridSigns_comp_gridDiagEquiv_symm (hj : j ≤ D.m) :
    Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ j) ∘ (D.gridDiagEquiv j).symm =
      D.gridSigns true 0 j j :=
  sumElim_gridSignsAt_comp_gridDiagonalEquivAt_symm D.basisNumber D.r_add_one D.m_even D.t_odd.pos hj

end Nodes

end New.Data

end
