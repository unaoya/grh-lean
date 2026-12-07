module

public import KeyTheorems.ChainVolume.AuxiliaryForms.LiftCharacterStageRatios
public import AutomorphicTheory.ThetaLift.Grid.SquareNumbering
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplit
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import KeyTheorems.ChainVolume.AuxiliaryForms.TurnNormRatios
public import KeyTheorems.Exchange.Squares
public import KeyTheorems.Exchange.Squares.LiftCharacterRatios
public import KeyTheorems.Exchange.Squares.GridTurnLaw
public import KeyTheorems.Exchange.Squares.NumberedGridTurnData
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis
import all KeyTheorems.ChainVolume.AuxiliaryForms.LiftCharacterStageRatios

/-!
# Turning path data, and turns off the diagonal

A turn of a path replaces two sides of a square by the two other sides. The `m`-fold twist is `ϑ`,
the edge characters use the untwisted lift character of weight `-D.liftWeight j`, and
the vertical edges, whose character carries a power of `ϑ`, go from `Y^i_j` to `Y^i_(j+1)` and from
`Ỹ^i_j` to `Ỹ^i_(j+1)`. The forms that move in the grid of the `Y` are conjugate forms.

## Main definitions and results

* `ThetaLift.GridCorner.IsTurn.isGridPathDatum_turned`: the match of a path datum, after a Fourier transform
  in the column of the line if the turn is on the diagonal, is a path datum.
* `ThetaLift.TransfersGridPeriods`: path data pass forwards, and proportionality of periods passes
  backwards.
* `ThetaLift.transfersPeriods_off_diagonal`: a turn off the diagonal transfers periods.

Notions from other files:
* `ThetaLift.GridNode`: a triple `(z, a, b)`, the node `Y^a_b` if `z = false` and `Ỹ^b_a` if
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

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section


open Exchange

open Exchange

open Rows

open Exchange

noncomputable section


namespace ThetaLift

/-- The valuation-pair splitting of a modulus residue ring gives the turned datum and its
matching property with the exact matrix count. -/
theorem GridCorner.IsTurn.isGridPathDatum_turned_atModulus
    {E : Type} [Field E] [CMType E] (𝔪 : Modulus E)
    {ι : GridNode → Type} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {B T : Type} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {corner : GridCorner ι B T} {G : Subgroup (GridNodeFamily 𝔪.ResidueRing ι)}
    {χ : GridNode × GridNode → MulChar 𝔪.ResidueRing ℂ}
    {edges : Finset (GridNode × GridNode)} {N : ℕ}
    (h_turn : corner.IsTurn G χ edges) {Ψ' : GridEdgeTuple 𝔪.ResidueRing ι → ℂ}
    (h_old : IsGridPathDatum G χ N (corner.oldEdges edges) Ψ')
    (σ : ι corner.low ⊕ ι corner.high ≃ ι corner.fst ⊕ B)
    (ψ : AddChar 𝔪.ResidueRing ℂ) :
    let Ψ := corner.turned (corner.matchingCharacter χ) σ ψ Ψ'
    IsGridPathDatum G χ (Fintype.card (Matrix B T 𝔪.ResidueRing) * N) (corner.newEdges edges) Ψ ∧
      ∀ (S : GridEdgeTuple 𝔪.ResidueRing ι) (v' : Matrix T B 𝔪.ResidueRing),
        AreMatched ⊤ σ (corner.matchingCharacter χ)
          (fun X ↦ Ψ (corner.newTuple S X v')) (corner.columnFourier ψ Ψ' S v') := by
  obtain ⟨entries, -, h_entries⟩ := ValuationPairOps.exists_fullOrder 𝔪.ResidueRing
  let split := ValuationPairOps.residueRingOfOrder 𝔪 entries h_entries
  exact h_turn.isGridPathDatum_turned split h_old σ ψ


open Finset Function Matrix Exchange

/-- At an off-diagonal corner, a family satisfying the endpoint level and
diagonal conditions can be updated freely at the node removed by the turn.
The remaining edges avoid the removed node and the new endpoint. -/
private lemma isTurn_innerCorner {E : Type} [Field E] [CMType E]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {m a b : ℕ} {z : Bool} (𝔪 : Modulus E)
    (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ)
    (level : ∀ z : Bool, Subgroup (GL (ι (z, 0, m)) 𝔪.ResidueRing))
    (diagonal : ∀ j, GL (ι (false, j, j)) 𝔪.ResidueRing →* GL (ι (true, j, j)) 𝔪.ResidueRing)
    (hab : a < b) (hb : b < m) {w : Finset (GridNode × GridNode)}
    (hw : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1)) :
    (GridCorner.offDiagonal ι z a b).IsTurn (gridLevelAndDiagonalGroup m level diagonal)
      (gridEdgeResidueCharacter 𝔪 tame) w where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem e he := by simpa using hw e he
  vertical := by cases z <;> simp [IsGridVerticalEdge]
  edgeChar_fst := by simp [gridEdgeResidueCharacter, IsGridVerticalEdge]
  edgeChar_snd := by simp [gridEdgeResidueCharacter, IsGridVerticalEdge]
  apply_highExt g _ := (blockInlGL_sumEmpty _).symm
  updateLow_spec g hg k := by
    -- An admissible family is free at `(z, a, b)`, which is neither an end nor on the diagonal.
    have h_update : (GridCorner.offDiagonal ι z a b).updateLow g k = update g (z, a, b) k := by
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
private lemma edges_eq_oldEdges_innerCorner {m a b : ℕ} {z : Bool}
    (ι : GridNode → Type) (Γ' : TwoGridPath m)
    (q : GridPath 0 m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex)
    (hΓ' : Γ'.half z = q.down.right.append r) :
    Γ'.edges = (GridCorner.offDiagonal ι z a b).oldEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by
  cases z <;> simp [TwoGridPath.edges, hΓ', GridPath.edges_append, GridPath.edges]; grind

/-- If the half in the grid `z` is replaced by `q`, the two sides through `(a + 1, b + 1)`, then
`r`, the edges are these two sides and the edges of `q`, `r` and the other half. -/
private lemma edges_update_eq_newEdges_innerCorner {m a b : ℕ}
    (ι : GridNode → Type) (z : Bool) (Γ' : TwoGridPath m)
    (q : GridPath 0 m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex) :
    (⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ : TwoGridPath m).edges =
      (GridCorner.offDiagonal ι z a b).newEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by
  cases z <;> simp [TwoGridPath.edges, GridPath.edges_append, GridPath.edges]; grind


open Fintype in
/-- In an even sum of ranks, the two grid lift characters multiply to the rank
twist of the product character of the two stages. -/
lemma gridSquare_liftChar_mul_eq_rankTwist
    {E : Type} [Field E] [CMType E] [WeilData E] {levelModulus m a b : ℕ}
    (χ₀ χ : AutChar E) (gap : ℕ) (ϑ : MFoldTwist E levelModulus m)
    (z : Bool) (ha : a < m) (hb : b < m)
    {p q n : Type} [Fintype p] [Fintype q] [Fintype n]
    (h_even : 2 ∣ card n) (h_card : card p + card q = card n) :
    gridLiftChar χ₀ χ gap ϑ.toTameChar z a (card p) *
      gridLiftChar χ₀ χ gap ϑ.toTameChar (!z) b (card q) =
    rankTwist (untwistedLiftChar χ₀ χ gap (gridSquareUntwistedStage z ha hb) *
      untwistedLiftChar χ₀ χ gap (gridSquareTwistedStage z ha hb) *
        ϑ.toAutChar ^ (gridSquareTwistedStage z ha hb : ℕ)) n := by
  have h_ranks : (card p + (!z).toNat) / 2 + (card q + z.toNat) / 2 = card n / 2 := by
    cases z <;> simp <;> omega
  have h_char :
      untwistedLiftChar χ₀ χ gap (gridSquareUntwistedStage z ha hb) *
        untwistedLiftChar χ₀ χ gap (gridSquareTwistedStage z ha hb) =
      untwistedLiftChar χ₀ χ gap (a + 1) * untwistedLiftChar χ₀ χ gap (b + 1) := by
    cases z <;> simp [gridSquareTwistedStage, mul_comm (untwistedLiftChar χ₀ χ gap (b + 1))]
  rw [h_char]
  simpa only [gridLiftChar, gridSquareTwistedStage, Bool.not_not] using
    liftChar_mul_liftChar_eq_rankTwist χ₀ χ gap ϑ z a b p q n h_ranks

/-- The two edge residue characters give the product character of the two stages. -/
lemma gridSquare_residueCharacter
    {E : Type} [Field E] [CMType E] {m a b : ℕ}
    (M : Modulus E) (ω twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    (z : Bool) (ha : a < m) (hb : b < m) :
    gridEdgeResidueCharacter M (gridLiftTamePart ω twist) (columnEdge z a b) *
      gridEdgeResidueCharacter M (gridLiftTamePart ω twist) (rowEdge z a b) =
    M.charOfTamePart (ω ^ ((gridSquareTwistedStage z ha hb : ℕ) +
      (gridSquareUntwistedStage z ha hb : ℕ) : ℤ) * twist ^ (gridSquareTwistedStage z ha hb : ℕ)) := by
  rw [gridEdgeResidueCharacter_columnEdge_mul_rowEdge, gridSquare_stageSum]
  rfl

/-- The norm ratio calculated from the two stage numbers is the grid turn ratio. -/
lemma gridSquare_normRatio
    {E : Type} [Field E] [CMType E] [WeilData E] {levelModulus m t a b : ℕ}
    (χ₀ χ : AutChar E) (gap : ℕ) (allowed : Set (FinPlace E)) (z : Bool) (ha : a < m) (hb : b < m) :
    liftCharacterNormRatioProd (levelModulus := levelModulus) (m := m)
      χ₀ χ gap allowed t (gridSquareUntwistedStage z ha hb) (gridSquareTwistedStage z ha hb) =
    if z then turnRatio χ₀ χ gap allowed t b a else turnRatio χ₀ χ gap allowed t a b := by
  cases z <;> rfl

open Fintype in
/-- Exchange a sum of transported forms across an off-diagonal square. The
input form after the first path and the functional after the last path depend
only on the retained edges, so the square law applies for each retained tuple. -/
private lemma sum_formMap_eq_of_squareLaw {E : Type} [Field E] [CMType E]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {𝔪 : Modulus E} {z : Bool} {m a b k : ℕ} {s : ∀ i j : ℕ, ι (z, i, j) → ℤˣ}
    (V : ∀ i j, Space E (ι (z, i, j)) (s i j))
    (κ : ∀ i j, GInf E (s i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) 𝔪.ResidueRing →
      (V i (j + 1)).Form (κ i (j + 1)) →ₗ[ℂ] (V i j).Form (κ i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) 𝔪.ResidueRing →
      (V i j).Form (κ i j) →ₗ[ℂ] (V (i + 1) j).Form (κ (i + 1) j))
    {G : Subgroup (GridNodeFamily 𝔪.ResidueRing ι)}
    (χ : GridNode × GridNode → MulChar 𝔪.ResidueRing ℂ)
    {w : Finset (GridNode × GridNode)}
    (h_turn : (GridCorner.offDiagonal ι z a b).IsTurn G χ w)
    {q : GridPath 0 m a (b + 1)} {r : GridPath (a + 1) b k k}
    (hq : q.edges z ⊆ w) (hr : r.edges z ⊆ w)
    {σ : ι (z, a, b) ⊕ ι (z, a + 1, b + 1) ≃ ι (z, a, b + 1) ⊕ ι (z, a + 1, b)}
    {Ψ Ψ' : GridEdgeTuple 𝔪.ResidueRing ι → ℂ} {C : ℂ}
    (h_match : ∀ (S : GridEdgeTuple 𝔪.ResidueRing ι)
      (v' : Matrix Empty (ι (z, a + 1, b)) 𝔪.ResidueRing),
      AreMatched ⊤ σ ((GridCorner.offDiagonal ι z a b).matchingCharacter χ)
        (fun x : Matrix (ι (z, a + 1, b + 1)) (ι (z, a, b + 1) ⊕ ι (z, a + 1, b)) 𝔪.ResidueRing ↦
          Ψ ((GridCorner.offDiagonal ι z a b).newTuple S x v'))
        ((GridCorner.offDiagonal ι z a b).columnFourier 1 Ψ' S v'))
    (h_law : ∀ (f : (V a (b + 1)).Form (κ a (b + 1)))
      (l : (V (a + 1) b).Form (κ (a + 1) b) →ₗ[ℂ] ℂ),
      SquareLaw ((GridCorner.offDiagonal ι z a b).matchingCharacter χ) σ C
        (fun x : Matrix (ι (z, a + 1, b + 1)) (ι (z, a, b + 1) ⊕ ι (z, a + 1, b)) 𝔪.ResidueRing ↦
          l (down (a + 1) b x.toCols₂ (right a (b + 1) x.toCols₁ f)))
        (fun y : Matrix (ι (z, a, b + 1) ⊕ ι (z, a + 1, b)) (ι (z, a, b)) 𝔪.ResidueRing ↦
          l (right a b y.toRows₂ (down a b y.toRows₁ f))))
    (F : (V 0 m).Form (κ 0 m))
    {l : GridEdgeTuple 𝔪.ResidueRing ι → (V k k).Form (κ k k) →ₗ[ℂ] ℂ} (hl : DependsOn l w) :
    let pathMap (S : GridEdgeTuple 𝔪.ResidueRing ι) {i j i' j' : ℕ} (p : GridPath i j i' j') :=
      gridPathFormMap V κ (fun i j ↦ down i j (S (columnEdge z i j)))
        (fun i j ↦ right i j (S (rowEdge z i j))) p
    ∑ S ∈ gridTuplesOn 𝔪.ResidueRing ι ((GridCorner.offDiagonal ι z a b).oldEdges w),
        Ψ' S * l S (pathMap S (q.down.right.append r) F) =
      C * ∑ S ∈ gridTuplesOn 𝔪.ResidueRing ι ((GridCorner.offDiagonal ι z a b).newEdges w),
        Ψ S * l S (pathMap S (q.right.down.append r) F) := by
  intro pathMap
  let K : GridCorner ι (ι (z, a + 1, b)) Empty := GridCorner.offDiagonal ι z a b
  have h_map {i j i' j' : ℕ} (p : GridPath i j i' j') (hp : p.edges z ⊆ w) :
      DependsOn (fun S ↦ pathMap S p) (w : Set (GridNode × GridNode)) := fun S S' h ↦
    gridPathFormMap_congr (z := z) V κ
      (fun i j ↦ down i j (S (columnEdge z i j))) (fun i j ↦ right i j (S (rowEdge z i j)))
      (downMap' := fun i j ↦ down i j (S' (columnEdge z i j)))
      (rightMap' := fun i j ↦ right i j (S' (rowEdge z i j))) p
      (fun i j he ↦ congrArg (down i j) (h _ (hp he)))
      (fun i j he ↦ congrArg (right i j) (h _ (hp he)))
  have h_square : ∑ S ∈ gridTuplesOn 𝔪.ResidueRing ι (K.oldEdges w), Ψ' S * l S (pathMap S r (right a b
        (K.oldMatrix S).toRows₂ (down a b (K.oldMatrix S).toRows₁ (pathMap S q F)))) =
      C * ∑ S ∈ gridTuplesOn 𝔪.ResidueRing ι (K.newEdges w), Ψ S * l S (pathMap S r (down (a + 1) b
        (K.newMatrix S).toCols₂ (right a (b + 1) (K.newMatrix S).toCols₁ (pathMap S q F)))) := by
    simpa [card_congr of.symm] using h_turn.toHasDisjointTurnEdges.sum_eq_of_transported_forms
      (fun S ↦ pathMap S q F) (fun S _ ↦ l S ∘ₗ pathMap S r)
      (fun x f ↦ down (a + 1) b x.toCols₂ (right a (b + 1) x.toCols₁ f))
      (fun y f ↦ right a b y.toRows₂ (down a b y.toRows₁ f))
      (fun _ _ h ↦ LinearMap.congr_fun (h_map q hq h) F)
      (fun _ _ h ↦ by
        funext
        exact congrArg₂ LinearMap.comp (hl h) (h_map r hr h))
      h_match h_law
  simp only [pathMap, gridPathFormMap, gridPathFormMap_append, LinearMap.comp_apply]
  exact h_square

open Fintype in
/-- An off-diagonal square law transfers the grid periods with root count
multiplier one. The transformed datum uses the same matching character and
the same numbering of the square as the square law. -/
lemma transfersPeriods_off_diagonal
    {E I : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {m a b : ℕ} {z : Bool} {s : ∀ z i j, ι (z, i, j) → ℤˣ}
    (𝔪 : I → Modulus E)
    (tame : I → Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ)
    (level : ∀ ϑ z, Subgroup (GL (ι (z, 0, m)) (𝔪 ϑ).ResidueRing))
    (diagonal : ∀ ϑ j, GL (ι (false, j, j)) (𝔪 ϑ).ResidueRing →*
      GL (ι (true, j, j)) (𝔪 ϑ).ResidueRing)
    (V : ∀ z i j, Space E (ι (z, i, j)) (s z i j))
    (e : ∀ z i j, GInf E (s z i j) → ℂ)
    (down : ∀ ϑ z i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) (𝔪 ϑ).ResidueRing →
      (V z i (j + 1)).Form (e z i (j + 1)) →ₗ[ℂ] (V z i j).Form (e z i j))
    (right : ∀ ϑ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) (𝔪 ϑ).ResidueRing →
      (V z i j).Form (e z i j) →ₗ[ℂ] (V z (i + 1) j).Form (e z (i + 1) j))
    (P : ∀ (_ : I) (j : ℕ), j ≤ m → GInf E (s true j j) →
      (V false j j).Form (e false j j) →ₗ[ℂ] (V true j j).Form (e true j j) →ₗ[ℂ] ℂ)
    (hab : a < b) (hb : b < m)
    (σ : ι (z, a, b) ⊕ ι (z, a + 1, b + 1) ≃ ι (z, a, b + 1) ⊕ ι (z, a + 1, b))
    (κ : ℂ) (c : I → ℂˣ)
    (h_law : ∀ (ϑ : I) (f : (V z a (b + 1)).Form (e z a (b + 1)))
      (l : (V z (a + 1) b).Form (e z (a + 1) b) →ₗ[ℂ] ℂ),
      SquareLaw ((GridCorner.offDiagonal ι z a b).matchingCharacter
        (gridEdgeResidueCharacter (𝔪 ϑ) (tame ϑ))) σ (κ / c ϑ)
        (fun x : Matrix (ι (z, a + 1, b + 1)) (ι (z, a, b + 1) ⊕ ι (z, a + 1, b))
          (𝔪 ϑ).ResidueRing ↦ l (down ϑ z (a + 1) b x.toCols₂ (right ϑ z a (b + 1) x.toCols₁ f)))
        (fun y : Matrix (ι (z, a, b + 1) ⊕ ι (z, a + 1, b)) (ι (z, a, b))
          (𝔪 ϑ).ResidueRing ↦ l (right ϑ z a b y.toRows₂ (down ϑ z a b y.toRows₁ f))))
    (Γ' : TwoGridPath m) (q : GridPath 0 m a (b + 1))
    (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex)
    (hΓ' : Γ'.half z = q.down.right.append r) :
    let map (ϑ : I) (S : GridEdgeTuple (𝔪 ϑ).ResidueRing ι) (z' : Bool)
        {i j i' j' : ℕ} (p : GridPath i j i' j') :=
      gridPathFormMap (V z') (e z')
        (fun i j ↦ down ϑ z' i j (S (columnEdge z' i j)))
        (fun i j ↦ right ϑ z' i j (S (rowEdge z' i j))) p
    let period (Γ : TwoGridPath m) (Ψ : ∀ ϑ : I, GridEdgeTuple (𝔪 ϑ).ResidueRing ι → ℂ)
        (g : GInf E (s true Γ.diagonalIndex Γ.diagonalIndex))
        (x : I × (V false 0 m).Form (e false 0 m) × (V true 0 m).Form (e true 0 m)) :=
      ∑ S ∈ gridTuplesOn (𝔪 x.1).ResidueRing ι Γ.edges, Ψ x.1 S *
        P x.1 Γ.diagonalIndex Γ.diagonalIndex_le g (map x.1 S false (Γ.half false) x.2.1)
          (map x.1 S true (Γ.half true) x.2.2)
    let χ (ϑ : I) := gridEdgeResidueCharacter (𝔪 ϑ) (tame ϑ)
    let K := GridCorner.offDiagonal ι z a b
    TransfersGridPeriods
      (fun ϑ Γ N Ψ ↦ IsGridPathDatum (gridLevelAndDiagonalGroup m (level ϑ) (diagonal ϑ))
        (χ ϑ) N Γ.edges Ψ)
      period Prod.fst Γ' ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ 1 c
      (fun Ψ' ϑ ↦ K.turned (K.matchingCharacter (χ ϑ)) σ 1 (Ψ' ϑ)) := by
  intro map period χ K N Ψ' hΨ'
  let Γ : TwoGridPath m := ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩
  let w : Finset (GridNode × GridNode) := q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z
  have h_old : Γ'.edges = K.oldEdges w := edges_eq_oldEdges_innerCorner ι Γ' q r hΓ'
  have h_new : Γ.edges = K.newEdges w := edges_update_eq_newEdges_innerCorner ι z Γ' q r
  have h_apart : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1) := by
    rintro ⟨u, v⟩ he
    grind [→ GridPath.eq_and_le_of_mem_edges, Prod.le_def]
  have h_turn (ϑ : I) : K.IsTurn (gridLevelAndDiagonalGroup m (level ϑ) (diagonal ϑ)) (χ ϑ) w :=
    isTurn_innerCorner (𝔪 ϑ) (tame ϑ) (level ϑ) (diagonal ϑ) hab hb h_apart
  let Ψ (ϑ : I) := K.turned (K.matchingCharacter (χ ϑ)) σ 1 (Ψ' ϑ)
  have h_datum (ϑ : I) :
      IsGridPathDatum (gridLevelAndDiagonalGroup m (level ϑ) (diagonal ϑ)) (χ ϑ) (1 * N ϑ) Γ.edges (Ψ ϑ) ∧
      ∀ (S : GridEdgeTuple (𝔪 ϑ).ResidueRing ι)
        (v' : Matrix Empty (ι (z, a + 1, b)) (𝔪 ϑ).ResidueRing),
        AreMatched ⊤ σ (K.matchingCharacter (χ ϑ)) (fun x ↦ Ψ ϑ (K.newTuple S x v'))
          (K.columnFourier 1 (Ψ' ϑ) S v') := by
    have h_datum_old : IsGridPathDatum (gridLevelAndDiagonalGroup m (level ϑ) (diagonal ϑ))
        (χ ϑ) (N ϑ) (K.oldEdges w) (Ψ' ϑ) := by
      simpa only [← h_old] using hΨ' ϑ
    simpa [Ψ, h_new, card_congr of.symm] using
      (h_turn ϑ).isGridPathDatum_turned_atModulus (𝔪 ϑ) h_datum_old σ 1
  refine ⟨fun ϑ ↦ (h_datum ϑ).1, fun Ξ hΞ g ↦ ?_⟩
  have h_cross (ϑ : I) (F : (V z 0 m).Form (e z 0 m))
      (l : GridEdgeTuple (𝔪 ϑ).ResidueRing ι →
        (V z Γ'.diagonalIndex Γ'.diagonalIndex).Form (e z Γ'.diagonalIndex Γ'.diagonalIndex) →ₗ[ℂ] ℂ)
      (hl : DependsOn l ((Γ'.half !z).edges !z)) :
      ∑ S ∈ gridTuplesOn (𝔪 ϑ).ResidueRing ι Γ'.edges, Ψ' ϑ S * l S (map ϑ S z (q.down.right.append r) F) =
      κ / c ϑ * ∑ S ∈ gridTuplesOn (𝔪 ϑ).ResidueRing ι Γ.edges, Ψ ϑ S * l S (map ϑ S z (q.right.down.append r) F) := by
    rw [h_old, h_new]
    exact sum_formMap_eq_of_squareLaw (𝔪 := 𝔪 ϑ) (z := z) (V z) (e z) (down ϑ z) (right ϑ z)
      (χ ϑ) (h_turn ϑ) (q := q) (r := r) (by grind) (by grind) (h_datum ϑ).2 (h_law ϑ) F
      (hl.mono (by grind))
  have h_map (ϑ : I) (z' : Bool) (S S' : GridEdgeTuple (𝔪 ϑ).ResidueRing ι)
      {i j i' j' : ℕ} (p : GridPath i j i' j')
      (h : ∀ edge ∈ p.edges z', S edge = S' edge) : map ϑ S z' p = map ϑ S' z' p :=
    gridPathFormMap_congr (z := z') (V z') (e z')
      (fun i j ↦ down ϑ z' i j (S (columnEdge z' i j)))
      (fun i j ↦ right ϑ z' i j (S (rowEdge z' i j)))
      (downMap' := fun i j ↦ down ϑ z' i j (S' (columnEdge z' i j)))
      (rightMap' := fun i j ↦ right ϑ z' i j (S' (rowEdge z' i j))) p
      (fun i j he ↦ congrArg (down ϑ z' i j) (h _ he))
      (fun i j he ↦ congrArg (right ϑ z' i j) (h _ he))
  have h_period (x : I × (V false 0 m).Form (e false 0 m) × (V true 0 m).Form (e true 0 m)) :
      period Γ' Ψ' g x = κ / c x.1 * period Γ Ψ g x := by
    obtain ⟨ϑ, F₀, F₁⟩ := x
    cases z
    · simpa [period, hΓ', Γ] using h_cross ϑ F₀
        (fun S ↦ (P ϑ Γ'.diagonalIndex Γ'.diagonalIndex_le g).flip (map ϑ S true (Γ'.half true) F₁))
        fun S S' h ↦ by simp only [h_map ϑ true S S' (Γ'.half true) h]
    · simpa [period, hΓ', Γ] using h_cross ϑ F₁
        (fun S ↦ P ϑ Γ'.diagonalIndex Γ'.diagonalIndex_le g (map ϑ S false (Γ'.half false) F₀))
        fun S S' h ↦ by simp only [h_map ϑ false S S' (Γ'.half false) h]
  obtain ⟨β, hβ⟩ := hΞ g
  refine ⟨κ * β, fun x ↦ ?_⟩
  have h_prop : period Γ Ψ g x = β * Ξ x := hβ x
  rw [h_period, h_prop]
  simp only [div_eq_mul_inv]
  ring


end ThetaLift

end
