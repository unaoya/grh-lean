module

public import AutomorphicTheory.ThetaLift.Grid.SquareNumbering
public import New.YoungDiagram.Grids.CornerCounts
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplit
public import New.LowerBound.GridPaths.PathData
public import New.LowerBound.Chain.Moduli
public import KeyTheorems.Exchange.Squares
public import KeyTheorems.Exchange.Squares.GridTurnLaw
public import KeyTheorems.Exchange.Squares.NumberedGridTurnData

/-!
# Turning path data, and turns off the diagonal

A turn of a path replaces two sides of a square by the two other sides. The `m`-fold twist is `ϑ`,
the characters of the edges are built from `D.untwistedLiftChar j`, of weight `-D.liftWeight j`, and
the vertical edges, whose character carries a power of `ϑ`, go from `Y^i_j` to `Y^i_(j+1)` and from
`Ỹ^i_j` to `Ỹ^i_(j+1)`. The forms that move in the grid of the `Y` are conjugate forms.

## Main definitions and results

* `ThetaLift.GridCorner.IsTurn.isGridPathDatum_turned`: the match of a path datum, after a Fourier transform
  in the column of the line if the turn is on the diagonal, is a path datum.
* `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower`: the exchange
  `Exchange.one_square_identity_of_isEdgeFamily` on a square of a grid, with a constant
  `κ / c ϑ` whose denominator has, up to a power of the norm, the absolute value
  `New.Data.turnRatio`.
* `ThetaLift.TransfersGridPeriods`: path data pass forwards, and proportionality of periods passes
  backwards.
* `New.Data.exists_transfersPeriods_off_diagonal`: a turn off the diagonal transfers periods.

Notions from other files:
* `New.Data.GridNode`: a triple `(z, a, b)`, the node `Y^a_b` if `z = false` and `Ỹ^b_a` if
  `z = true`. Its index set is `D.NodeIndex`, which is `D.GridIndex z a b`.
* `ThetaLift.GridEdgeTuple`: a matrix over the residue ring modulo `gridModulus ϑ` for each pair of
  nodes. The modulus is that of the twist `ϑ` times a power of the product of the chosen places. A
  `ThetaLift.GridNodeFamily` is an invertible matrix `g q` for each node `q`; it takes the matrix `S e`
  on an edge `e = (p, q)` to `(g q)⁻¹ * S e * g p`. It lies in the group `gridLevelAndDiagonalGroup`
  if at each of the two starting nodes it lies in the level of the node and at each node
  `(true, a, a)` it is `g ⊕ 1` for its element `g` at `(false, a, a)`.
* `ThetaLift.IsGridPathDatum G χ N w`: a function of the matrices on the edges `w` that admissible families
  fix up to `gridEdgeCharProd`, that vanishes unless the vertical edges carry split injective matrices,
  and whose values are sums of at most `N` roots of unity.
* `Exchange.AreMatched`: matched functions, `Φ(x_γ) = χ(det γ) Ψ(y_γ)` with both supported on such
  matrices, `y_γ` being the first columns of `γ` and `x_γ` the last rows of `γ⁻¹`. The subring
  argument, here `⊤`, is where the entries of `γ` and `γ⁻¹` lie. `Exchange.matchOf` is the match
  of a function.
* `Exchange.SquareLaw` with constant `C`, for functions `L` and `L'` on matrices over a finite
  ring: `∑ Ψ L' = C ∑ Φ L` for all matched `Φ`, `Ψ`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

/-! ## The exchange on a square of the grids -/

section GridSquare

open Fintype Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

variable (D) in
/-- The ratio of the turn at `(i, j)`: the product over `1 ≤ s ≤ D.t` of the ratios of Hecke values
at `s` of the character `untwistedLiftChar (i + 1) * untwistedLiftChar (j + 1)` at the twist
`ϑ ^ (j + 1)`. -/
noncomputable def turnRatio (i j : ℕ) (ϑ : D.MFoldTwist) : ℝ :=
  let ξ := ϑ.pow (j + 1)
  (D.untwistedLiftChar (i + 1) * D.untwistedLiftChar (j + 1)).lValueNormRatioProd
    ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q D.t

/-- The critical pair of a square: the character `ν = untwistedLiftChar (a + 1) * untwistedLiftChar
(b + 1)`, of weight `-(D.liftWeight (a + 1) + D.liftWeight (b + 1))`, with its tame part `tamePart`
and the integer `z = D.t`. In a critical pair (`D.CriticalPair`) minus the weight is at least `z`
and at most `4 * D.b` at every infinite place. -/
noncomputable def squarePair (ha : a < D.m) (hb : b < D.m) : D.CriticalPair where
  character := D.untwistedLiftChar (a + 1) * D.untwistedLiftChar (b + 1)
  negWeight := D.liftWeight (b + 1) + D.liftWeight (a + 1)
  tamePart := D.chiMLocal ^ (a + 1 + (b + 1) : ℤ)
  z := D.t
  hasWeight := by
    -- the weights add, and the tame parts multiply
    simpa [← zpow_add] using! (D.untwistedLiftChar_hasWeight a.succ).mul
      (D.untwistedLiftChar_hasWeight b.succ)
  tamePart_eq_one := by simp_all
  z_mem := by grind
  le_negWeight := by grind [Pi.add_apply]
  negWeight_le v := by
    simp only [Pi.add_apply]
    grind [liftWeight_le_two_mul_b]

/-- The pair `squarePair ha hb` of the square `(a, b)` is ramified: its tame part is nontrivial
exactly at the chosen places. -/
lemma isRamified_squarePair (ha : a < D.m) (hb : b < D.m) : (squarePair ha hb).IsRamified :=
  D.chiMLocal_zpow_ne_one_iff_isChosen (a + 1 + (b + 1)) (by omega) (by omega)

/-- For `i, j < D.m` the ratio `turnRatio i j` of a turn is the product of the ratios of Hecke
values of a ramified critical pair at the powers `ϑ ^ (j + 1)` of the twists. -/
lemma isRamifiedRatio_turnRatio {i j : ℕ} (hi : i < D.m) (hj : j < D.m) :
    D.IsRamifiedRatio (D.turnRatio i j) :=
  ⟨squarePair hi hj, ⟨j + 1, by omega, by omega⟩, isRamified_squarePair hi hj, fun _ ↦ rfl⟩

lemma isRamifiedRatio_turnRatio_of_mem (s : ℕ × ℕ)
    (hs : s ∈ Finset.range D.m ×ˢ Finset.range D.m) : D.IsRamifiedRatio (D.turnRatio s.1 s.2) :=
  isRamifiedRatio_turnRatio (by grind) (by grind)

/-- Let `a, b < D.m`, let `r` be the sum of the ranks of the corners `(a, b + 1)` and `(a + 1, b)`
of the grid `z`, and let `p`, `q` be index types with `card p + card q = r`. The character
`gridChar ϑ z a p` of the edges of the lifts times `gridChar ϑ (!z) b q`, that of the edges of the
transposed lifts, is `rankTwist` of the product `ν * ϑ.toAutChar ^ n` in the rank `r`. Here
`ν = (squarePair ha hb).character = D.untwistedLiftChar (a + 1) * D.untwistedLiftChar (b + 1)`, with
`D.untwistedLiftChar j` the untwisted character of the `j`-th lift, `ϑ.toAutChar` is the character
of the twist `ϑ`, and `n = a + 1` if `z`, `n = b + 1` otherwise. -/
lemma gridChar_mul_gridChar_eq_rankTwist (z : Bool) (ha : a < D.m) (hb : b < D.m) (ϑ : D.MFoldTwist)
    {p q : Type} [Fintype p] [Fintype q]
    (hpq : card p + card q = card (D.GridIndex z a (b + 1)) + card (D.GridIndex z (a + 1) b)) :
    gridChar ϑ z a p * gridChar ϑ (!z) b q =
      rankTwist ((squarePair ha hb).character * ϑ.toAutChar ^ ((if z then a else b) + 1))
        (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
  -- The sum of the two ranks is even, so the rounded halves of `card p` and `card q` add up.
  have h_half : (card p + (!z).toNat) / 2 + (card q + z.toNat) / 2 =
      card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) / 2 := by
    cases z <;> simp_all [card_gridIndex] <;> grind
  rw [rankTwist, ← h_half]
  cases z <;> simp only [squarePair, gridChar, liftChar, TameChar.pow, TameChar.one, Bool.cond_true,
    Bool.cond_false, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, ite_true,
    ite_false, Bool.false_eq_true, pow_add] <;> ac_rfl

/-- For the sum `W` of the corners `(a, b + 1)` and `(a + 1, b)` of the square, half the rank of
`W` minus its number of negative signs is at most `(squarePair ha hb).negWeight τ`, minus the
weight of the pair of the square at the infinite place `τ`. The signs are `D.gridSigns z 0`, those
of the nodes of the grid `z` (offset `0`). -/
lemma card_gridIndex_square_le (z : Bool) (ha : a < D.m) (hb : b < D.m)
    (τ : NumberField.InfinitePlace D.E) :
    (card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) : ℤ) ≤
      2 * ((squarePair ha hb).negWeight τ : ℤ) +
        2 * (negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) : ℤ) := by
  -- both ranks are at most `2 * D.n D.m ≤ 2 * D.halfGap`, and both weights are at least `D.halfGap`
  have h_n : D.n D.m ≤ D.halfGap := D.nat_le_of_hasLogBound
  simp only [squarePair, Fintype.card_sum, Pi.add_apply, negCount_sumElim, Nat.cast_add]
  grw [card_gridIndex_le, card_gridIndex_le, h_n] <;> grind

/-- Crossing the square `(a, b)` of the grid `z`, for `a, b < m`: there are a constant `κ`, a
numbers `c ϑ ≠ 0` with the following property, using `gridSquareEquivAt` for the indices. Let `f`
be a form at the node `(a, b + 1)` and `l` a functional on the forms at the node `(a + 1, b)`. Then the values of `l` at the images of `f` through `(a + 1, b + 1)`, by a
lift and a transposed lift, each by a matrix modulo `gridModulus ϑ`, and through `(a, b)`, by a
transposed lift and a lift, satisfy the square law with constant `κ / c ϑ`; the constant `κ` may be
`0`. The character of the law is the inverse of the product of the residue characters of the
edges from `(a, b)` to `(a, b + 1)` (`columnEdge`) and to `(a + 1, b)` (`rowEdge`). The numbers
`c ϑ` have absolute value `turnRatio` up to a constant and a power of the norm of the modulus of
`ϑ`. -/
lemma exists_squareLaw_grid_hasAbsUpToNormPower (z : Bool) (ha : a < D.m) (hb : b < D.m) :
    ∃ (κ : ℂ) (c : D.MFoldTwist → ℂˣ),
      D.HasAbsUpToSomeNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
        (if z then D.turnRatio b a else D.turnRatio a b) ∧
      ∀ (ϑ : D.MFoldTwist) (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
        SquareLaw (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart) (columnEdge z a b) *
          gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart) (rowEdge z a b))⁻¹
          (gridSquareEquivAt D.basisNumber D.t z a b) (κ / c ϑ)
          -- the lift of `f`, then the transposed lift
          (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
              (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
            l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
          -- the transposed lift of `f`, then the lift
          (fun y : Matrix (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b)
              (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ↦
            l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))) := by
  -- The character of the square is `(ν * ϑ.toAutChar ^ n)⁻¹` for `ν = pair.character`, with
  -- `n = a + 1` if `z` and `n = b + 1` otherwise. It is tame, and a function `c` of `ϑ` with
  -- `‖c ϑ‖ ^ 2` a constant times `lValueProd` of this character has the absolute value
  -- `turnRatio` up to a constant and a power of the norm.
  let pair : D.CriticalPair := squarePair ha hb
  let n : D.LiftIndex := ⟨(if z then a else b) + 1, by grind⟩
  have h_signs : negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) =
      negCount (D.gridSigns z 0 (a + 1) (b + 1)) + negCount (D.gridSigns z 0 a b) := by
    simp [negCount_gridSigns, add_comm]
  have h_rank : card (D.GridIndex z (a + 1) (b + 1)) = card (D.GridIndex z a b) + 2 * D.t := by
    cases z <;> simp [card_gridIndex] <;> grind
  have h_ratio : (fun ϑ : D.MFoldTwist ↦
      let ξ := ϑ.pow n
      pair.character.lValueNormRatioProd ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q pair.z) =
      if z then D.turnRatio b a else D.turnRatio a b := by
    funext ϑ
    cases z <;> simp [pair, n, squarePair, turnRatio, mul_comm (D.untwistedLiftChar (b + 1))]
  -- On the two kept corners together at least two more signs are positive than negative.
  have h_few_neg :
      2 * negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) + 2 ≤
        card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
    cases z <;> simp [card_gridIndex, negCount_gridSigns] <;> grind
  have h_chars (ϑ : D.MFoldTwist) {p q : Type} [Fintype p] [Fintype q]
      (hpq : card p + card q = card (D.GridIndex z a (b + 1)) + card (D.GridIndex z (a + 1) b)) :
      gridChar ϑ z a p * gridChar ϑ (!z) b q =
        rankTwist (pair.character * ϑ.toAutChar ^ n.val)⁻¹⁻¹
          (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
    simpa only [inv_inv] using gridChar_mul_gridChar_eq_rankTwist z ha hb ϑ hpq
  have h_square : ∃ (C : ℝ) (κ : ℂ), ∀ ϑ : D.MFoldTwist, ∃ c ≠ (0 : ℂ),
      ‖c‖ ^ 2 = C * lValueProd (D.twistModulus ϑ D.natB).places
        (pair.character * ϑ.toAutChar ^ n.val)⁻¹ D.t ∧
      ∀ (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
        SquareLaw ((gridModulus ϑ).charOfTamePart (pair.tamePart * ϑ.tamePart ^ n.val))⁻¹
          (gridSquareEquivAt D.basisNumber D.t z a b)
          (κ / c) (fun x ↦ l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
          (fun y ↦ l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))) :=
    one_square_identity_of_isEdgeFamily (D.gridSpace 0 z a b) (D.gridSpace 0 z (a + 1) (b + 1))
      (D.gridSpace 0 z a (b + 1))
      (D.gridSpace 0 z (a + 1) b) (isEdgeFamily_grid_succ_right id ha hb)
      (isEdgeFamily_grid_succ_left id ha hb) (isEdgeFamily_grid_succ_left id ha hb.le)
      (isEdgeFamily_grid_succ_right id ha.le hb) (gridSquareEquivAt D.basisNumber D.t z a b) h_signs D.t h_rank h_few_neg
      (card_gridIndex_square_le z ha hb)
      (pair.isTameFor_inv_mul_pow (isRamified_squarePair ha hb) D.natB n) h_chars
  choose C κ c hc_ne hc_norm h_law using h_square
  refine ⟨κ, fun ϑ ↦ Units.mk0 (c ϑ) (hc_ne ϑ), ?_, fun ϑ f l ↦ ?_⟩
  · simpa only [h_ratio, Units.val_mk0] using
      (Exists.intro _ (pair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd D.natB n hc_norm) :
        D.HasAbsUpToSomeNormPower _ _)
  · rw [gridEdgeResidueCharacter_columnEdge_mul_rowEdge]
    exact h_law ϑ f l

end GridSquare

/-!
## Transfers of periods, and turns off the diagonal

The period transfer of a turn composes with the transfers of the other turns.
-/

section RowLadder

open Fintype Finset Matrix Function Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

/-- Let `a < b < m`, let `z` select one of the two grids and let `ϑ` be any `m`-fold twist. If the
edges `w` avoid the node `(z, a, b)` and do not end at `(z, a + 1, b + 1)`, then the corner at
`(z, a, b)` is a turn of a path whose other edges are `w`: it meets the conditions
(`GridCorner.IsTurn`) for replacing the two sides of the square at `(z, a, b)` by the two sides at
`(z, a + 1, b + 1)`. -/
lemma isTurn_innerCorner {z : Bool} (hab : a < b) (hb : b < D.m) (ϑ : D.MFoldTwist)
    {w : Finset (GridNode × GridNode)}
    (hw : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1)) :
    (GridCorner.offDiagonal D.NodeIndex z a b).IsTurn
      (gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
        (fun z ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
        (fun a ↦ blockInlGL (D.gridDiagEquiv a)))
      (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) w where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem e he := by simpa using hw e he
  vertical := by cases z <;> simp [IsGridVerticalEdge]
  edgeChar_fst := by simp [gridEdgeResidueCharacter, IsGridVerticalEdge]
  edgeChar_snd := by simp [gridEdgeResidueCharacter, IsGridVerticalEdge]
  apply_highExt g _ := (blockInlGL_sumEmpty _).symm
  updateLow_spec g hg k := by
    -- An admissible family is free at `(z, a, b)`, which is neither an end nor on the diagonal.
    have h_update : (GridCorner.offDiagonal D.NodeIndex z a b).updateLow g k = update g (z, a, b) k := by
      simp [GridCorner.updateLow]
    dsimp only
    rw [h_update]
    refine ⟨⟨fun z' ↦ ?_, fun j ↦ ?_⟩, update_self ..,
      (update_self ..).trans (blockInlGL_sumEmpty k).symm, fun q hq _ ↦ update_of_ne hq ..⟩
    · rw [update_of_ne (by grind)]
      exact hg.1 z'
    · rw [update_of_ne (by grind), update_of_ne (by grind), hg.2 j]

/-- If the half in the grid `z` of `Γ'` is `q`, the two sides through `(a, b)`, then `r`, the edges
of `Γ'` are these two sides and the edges of `q`, `r` and the other half. -/
lemma edges_eq_oldEdges_innerCorner {z : Bool} (Γ' : TwoGridPath D.m)
    (q : GridPath 0 D.m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex)
    (hΓ' : Γ'.half z = q.down.right.append r) :
    Γ'.edges = (GridCorner.offDiagonal D.NodeIndex z a b).oldEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by
  cases z <;> simp [TwoGridPath.edges, hΓ', GridPath.edges_append, GridPath.edges]; grind

/-- If the half in the grid `z` is replaced by `q`, the two sides through `(a + 1, b + 1)`, then
`r`, the edges are these two sides and the edges of `q`, `r` and the other half. -/
lemma edges_update_eq_newEdges_innerCorner (z : Bool) (Γ' : TwoGridPath D.m)
    (q : GridPath 0 D.m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex) :
    (⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ : TwoGridPath D.m).edges =
      (GridCorner.offDiagonal D.NodeIndex z a b).newEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by
  cases z <;> simp [TwoGridPath.edges, GridPath.edges_append, GridPath.edges]; grind

/-- The exchange at the corner `(a, b)` of the grid `z`, for one twist `ϑ`. Let `q` be a grid path
from `(0, D.m)` to `(a, b + 1)` and `r` one from `(a + 1, b)` to a diagonal node `(k, k)`. Let the
corner be a turn of a path whose other edges `w` contain those of `q` and `r`, let `Ψ` match the
column Fourier transform of `Ψ'`, and let the square law hold with constant `C`. Carry a form `F`
at `(0, D.m)` along `q`, two sides of the square and `r`, and read it at `(k, k)` by functionals
`l S` that depend on the tuple `S` only through its matrices on `w`. Then the sum against `Ψ'`
through `(a, b)` is `C` times the sum against `Ψ` through `(a + 1, b + 1)`. -/
lemma sum_formMap_eq_of_squareLaw {z : Bool} {ϑ : D.MFoldTwist} {w : Finset (GridNode × GridNode)}
    (h_turn : (GridCorner.offDiagonal D.NodeIndex z a b).IsTurn
      (gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
        (fun z ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
        (fun a ↦ blockInlGL (D.gridDiagEquiv a)))
      (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) w) {k : ℕ} {q : GridPath 0 D.m a (b + 1)}
    {r : GridPath (a + 1) b k k} (hq : q.edges z ⊆ w) (hr : r.edges z ⊆ w)
    {σ : D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1) ≃
      D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b} {Ψ Ψ' : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ} {C : ℂ}
    (h_match : ∀ (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex)
      (v' : Matrix Empty (D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing),
      AreMatched ⊤ σ ((GridCorner.offDiagonal D.NodeIndex z a b).matchingCharacter
        (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)))
        (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
            (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
          Ψ ((GridCorner.offDiagonal D.NodeIndex z a b).newTuple S x v'))
        ((GridCorner.offDiagonal D.NodeIndex z a b).columnFourier 1 Ψ' S v'))
    (h_law : ∀ (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
      SquareLaw ((GridCorner.offDiagonal D.NodeIndex z a b).matchingCharacter
        (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart))) σ C
        (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
            (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
          l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
        (fun y : Matrix (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b)
            (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ↦
          l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))))
    (F : D.GridForm z 0 D.m) {l : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → D.GridForm z k k →ₗ[ℂ] ℂ} (hl : DependsOn l w) :
    ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex ((GridCorner.offDiagonal D.NodeIndex z a b).oldEdges w),
        Ψ' S * l S ((q.down.right.append r).formMap S z F) =
      C * ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex ((GridCorner.offDiagonal D.NodeIndex z a b).newEdges w),
        Ψ S * l S ((q.right.down.append r).formMap S z F) := by
  let K : GridCorner D.NodeIndex (D.GridIndex z (a + 1) b) Empty := GridCorner.offDiagonal D.NodeIndex z a b
  -- The form at `(a, b + 1)` and the functional at `(a + 1, b)` depend on the preserved edges.
  have h_dep : DependsOn
      (fun (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (_ : Matrix Empty (D.GridIndex z (a + 1) b)
        (gridModulus ϑ).ResidueRing) ↦
        (q.formMap S z F, l S ∘ₗ r.formMap S z)) (w : Set (GridNode × GridNode)) := fun S S' h ↦ by
    simp only [q.formMap_congr (z := z) fun e he ↦ h e (hq he),
      r.formMap_congr (z := z) fun e he ↦ h e (hr he), hl h]
  -- The line is empty, so the sum over the rows has one term.
  have h_square : ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (K.oldEdges w), Ψ' S * l S (r.formMap S z (liftMove
        (K.oldMatrix S).toRows₂ (transposedMove (K.oldMatrix S).toRows₁ (q.formMap S z F)))) =
      C * ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (K.newEdges w), Ψ S * l S (r.formMap S z (transposedMove
        (K.newMatrix S).toCols₂ (liftMove (K.newMatrix S).toCols₁ (q.formMap S z F)))) := by
    simpa [card_congr of.symm] using h_turn.sum_eq_of_squareLaw h_match
      (fun i : D.GridForm z a (b + 1) × (D.GridForm z (a + 1) b →ₗ[ℂ] ℂ) ↦ h_law i.1 i.2) h_dep
  -- The blocks of the matrices of the square are, by definition, the matrices on its sides.
  simp only [GridPath.formMap, ThetaLift.gridPathFormMap, ThetaLift.gridPathFormMap_append, LinearMap.comp_apply]
  exact h_square

/-- Fix the data `D`, with `m = D.m`, let `a < b < m` and let `z` say which of the two halves of a
path is changed. A turn off the diagonal, at the corner `(a, b)` of that half, transfers periods
with bound `1` and nonzero numbers `c ϑ`, one for each `m`-fold twist `ϑ`, whose absolute value is,
up to a constant and a power of the norm of the modulus of `ϑ`, the ratio of Hecke values
`turnRatio` of the square (at `(b, a)` if `z`): the old half is `q`, the two sides through `(a, b)`,
then `r`, and the new half passes through `(a + 1, b + 1)` instead.
The transfer uses the path supplied by `ThetaLift.offDiagonalTurnDatum`. -/
lemma exists_transfersPeriods_off_diagonal (z : Bool) (hab : a < b) (hb : b < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ,
      D.HasAbsUpToSomeNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
        (if z then D.turnRatio b a else D.turnRatio a b) ∧
      ∀ (Γ' : TwoGridPath D.m) (q : GridPath 0 D.m a (b + 1))
        (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex),
        Γ'.half z = q.down.right.append r →
        ThetaLift.TransfersGridPeriods (fun ϑ Γ N Ψ ↦ ThetaLift.IsGridPathDatum
          (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
            (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
            (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
          (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) N Γ.edges Ψ)
          gridPeriod Prod.fst Γ' ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ 1 c
          (fun Ψ' ϑ ↦ ThetaLift.offDiagonalTurnDatum D.basisNumber D.t z a b
            (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart))
            (Ψ' ϑ)) := by
  -- The exchange on the square, applied to the form that arrives at it along `q`, shows that the
  -- period of `Ψ'` is `κ / c` times that of the turned datum `Ψ`, with a constant `κ`.
  obtain ⟨κ, c, hc, h_law⟩ := exists_squareLaw_grid_hasAbsUpToNormPower z (hab.trans hb) hb
  let σ : D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1) ≃
      D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b :=
    gridSquareEquivAt D.basisNumber D.t z a b
  refine ⟨c, hc, fun Γ' q r hΓ' N Ψ' hΨ' ↦ ?_⟩
  let Γ : TwoGridPath D.m := ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩
  let w : Finset (GridNode × GridNode) := q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z
  let K : GridCorner D.NodeIndex (D.GridIndex z (a + 1) b) Empty := GridCorner.offDiagonal D.NodeIndex z a b
  have h_old : Γ'.edges = K.oldEdges w := edges_eq_oldEdges_innerCorner Γ' q r hΓ'
  have h_new : Γ.edges = K.newEdges w := edges_update_eq_newEdges_innerCorner z Γ' q r
  have h_apart : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1) := by
    rintro ⟨u, v⟩ he
    grind [→ GridPath.eq_and_le_of_mem_edges, Prod.le_def]
  have h_turn (ϑ : D.MFoldTwist) : K.IsTurn
    (gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
      (fun z ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
      (fun a ↦ blockInlGL (D.gridDiagEquiv a)))
    (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) w := isTurn_innerCorner hab hb ϑ h_apart
  let Ψ (ϑ : D.MFoldTwist) :=
    let χ := gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)
    K.turned (K.matchingCharacter χ) σ 1 (Ψ' ϑ)
  have h_datum (ϑ : D.MFoldTwist) : ThetaLift.IsGridPathDatum
    (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
      (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
      (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
    (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) (1 * N ϑ) Γ.edges (Ψ ϑ) ∧
      ∀ (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (v' : Matrix Empty (D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing),
        AreMatched ⊤ σ (K.matchingCharacter
          (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart))) (fun x ↦ Ψ ϑ (K.newTuple S x v'))
          (K.columnFourier 1 (Ψ' ϑ) S v') := by
    have h_datum_old : ThetaLift.IsGridPathDatum
      (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
        (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
        (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
      (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) (N ϑ) (K.oldEdges w) (Ψ' ϑ) := by
      simpa only [← h_old] using hΨ' ϑ
    -- The line is empty, so there is only one column matrix and the bound is unchanged.
    obtain ⟨entries, -, h_entries⟩ := ValuationPairOps.exists_fullOrder (gridModulus ϑ).ResidueRing
    let split := ValuationPairOps.residueRingOfOrder (gridModulus ϑ) entries h_entries
    simpa [Ψ, h_new, card_congr of.symm] using
      (h_turn ϑ).isGridPathDatum_turned (split := split) h_datum_old σ 1
  refine ⟨fun ϑ ↦ (h_datum ϑ).1, fun Ξ hΞ g ↦ ?_⟩
  -- The exchange for a form `F` that starts in the grid `z`, read by functionals `l S` that depend
  -- on the other half of the path only.
  have h_cross (ϑ : D.MFoldTwist) (F : D.GridForm z 0 D.m)
      (l : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → D.GridForm z Γ'.diagonalIndex Γ'.diagonalIndex →ₗ[ℂ] ℂ)
      (hl : DependsOn l ((Γ'.half !z).edges !z)) :
      ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex Γ'.edges, Ψ' ϑ S * l S ((q.down.right.append r).formMap S z F) =
      κ / c ϑ * ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex Γ.edges, Ψ ϑ S * l S ((q.right.down.append r).formMap S z F) := by
    rw [h_old, h_new]
    exact sum_formMap_eq_of_squareLaw (h_turn ϑ) (by grind) (by grind) (h_datum ϑ).2 (h_law ϑ) F
      (hl.mono (by grind))
  have h_period : ∀ x : D.PeriodTriple, gridPeriod Γ' Ψ' g x = κ / c x.1 * gridPeriod Γ Ψ g x := by
    rintro ⟨ϑ, F₀, F₁⟩
    -- The form that starts in the grid `z` crosses the square, the other half gives the functional.
    cases z
    · simpa [gridPeriod, hΓ', Γ] using h_cross ϑ F₀
        (fun S ↦ (diagonalPeriodForm ϑ Γ'.diagonalIndex_le g).flip
          ((Γ'.half true).formMap S true F₁))
        fun S S' h ↦ by simp only [(Γ'.half true).formMap_congr (z := true) h]
    · simpa [gridPeriod, hΓ', Γ] using h_cross ϑ F₁
        (fun S ↦ diagonalPeriodForm ϑ Γ'.diagonalIndex_le g ((Γ'.half false).formMap S false F₀))
        fun S S' h ↦ by simp only [(Γ'.half false).formMap_congr (z := false) h]
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ∀ x : D.PeriodTriple, gridPeriod Γ Ψ g x = β * Ξ x := hΞ g
  exact ⟨κ * β, fun x ↦ by simp [h_period, hβ, field]⟩

end RowLadder

end New.Data

end
