module

public import AutomorphicTheory.ThetaLift.Grid.SquareNumbering
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplit
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import KeyTheorems.ChainVolume.AuxiliaryForms.TurnNormRatios
public import KeyTheorems.Exchange.Squares
public import KeyTheorems.Exchange.Squares.GridTurnLaw
public import KeyTheorems.Exchange.Squares.NumberedGridTurnData
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-!
# Turning path data, and turns off the diagonal

A turn of a path replaces two sides of a square by the two other sides. The `m`-fold twist is `ϑ`,
the edge characters use the untwisted lift character of weight `-D.liftWeight j`, and
the vertical edges, whose character carries a power of `ϑ`, go from `Y^i_j` to `Y^i_(j+1)` and from
`Ỹ^i_j` to `Ỹ^i_(j+1)`. The forms that move in the grid of the `Y` are conjugate forms.

## Main definitions and results

* `ThetaLift.GridCorner.IsTurn.isGridPathDatum_turned`: the match of a path datum, after a Fourier transform
  in the column of the line if the turn is on the diagonal, is a path datum.
* `ThetaLift.exists_squareLaw_grid_hasAbsUpToNormPower`: the exchange
  `Exchange.one_square_identity_of_isEdgeFamily` on a square of a grid, with a constant
  `κ / c ϑ` whose denominator has, up to a power of the norm, the absolute value
  `ThetaLift.turnRatio`.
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

namespace ClassField

/-- Dividing by a line factor whose inverse squared norm is a power of the residue-ring order
preserves the norm law when that order is a common multiple of the twisting norms. -/
lemma HasAbsUpToSomeNormPower.div_of_norm_sq_mul_residueCard_eq_one
    {E T : Type} [Field E] [CMType E] (𝔪 : T → Modulus E)
    {q : T → ℕ} (h_q : ∀ θ, q θ ≠ 0) {a : ℕ}
    (h_card : ∀ θ, Fintype.card (𝔪 θ).ResidueRing = a * q θ)
    {c line : T → ℂˣ} {f : T → ℝ} {n : ℕ}
    (h_c : HasAbsUpToSomeNormPower q (fun θ ↦ (c θ : ℂ)) f)
    (h_line : ∀ θ, ‖(line θ : ℂ)‖ ^ 2 * Fintype.card (𝔪 θ).ResidueRing ^ n = 1) :
    HasAbsUpToSomeNormPower q (fun θ ↦ ((c θ / line θ : ℂˣ) : ℂ)) f := by
  have h_inv : HasAbsUpToSomeNormPower q (fun θ ↦ (line θ : ℂ)⁻¹) 1 :=
    ⟨n, HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow 𝔪 q a h_card 1 n (fun θ ↦ by
      simpa [norm_inv, ← inv_pow] using inv_eq_of_mul_eq_one_right (h_line θ))⟩
  simpa [Units.val_div_eq_div_val, div_eq_mul_inv, Pi.mul_def] using h_c.mul h_q h_inv

end ClassField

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


/-- The ratio of the turn at `(i, j)` is the product over `1 ≤ s ≤ t` of the
ratios of Hecke values of the product of the two untwisted lift characters
at the twist raised to `j + 1`. -/
noncomputable def turnRatio {E : Type} [Field E] [CMType E] [WeilData E]
    {levelModulus m : ℕ} (χ₀ χ : AutChar E) (gap : ℕ)
    (allowed : Set (FinPlace E)) (t i j : ℕ)
    (ϑ : ClassField.MFoldTwist E levelModulus m) : ℝ :=
  let ξ := ClassField.TameChar.pow ϑ.toTameChar (j + 1)
  (untwistedLiftChar χ₀ χ gap (i + 1) * untwistedLiftChar χ₀ χ gap (j + 1)).lValueNormRatioProd
    ξ.toAutChar allowed ξ.Q t

/-- The two untwisted lift characters of the square have a critical pair whose
weight is the sum of the two lift weights and whose evaluation point is `t`. -/
noncomputable def squarePair {E : Type} [Field E] [CMType E] [WeilData E]
    {χ₀ χ : AutChar E} {κ : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (halfGap t a b : ℕ) (allowed : Set (FinPlace E)) (weightUpper : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (κ v) halfGap 0 : ℤ)) 1)
    (hχ : χ.HasWeight 0 ω) (hOff : ∀ w ∉ allowed, ω w = 1)
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_cap : ∀ v, ((liftWeightAt (κ v) halfGap (b + 1) +
      liftWeightAt (κ v) halfGap (a + 1) : ℕ) : ℝ) ≤ weightUpper) :
    ClassField.CriticalPair E allowed t weightUpper where
  character := untwistedLiftChar χ₀ χ (2 * halfGap) (a + 1) *
    untwistedLiftChar χ₀ χ (2 * halfGap) (b + 1)
  negWeight := fun v ↦ liftWeightAt (κ v) halfGap (b + 1) + liftWeightAt (κ v) halfGap (a + 1)
  tamePart := ω ^ (a + 1 + (b + 1) : ℤ)
  z := t
  hasWeight := by
    have h_a := untwistedLiftChar_hasWeight h₀ hχ (2 * halfGap) (a + 1)
    have h_b := untwistedLiftChar_hasWeight h₀ hχ (2 * halfGap) (b + 1)
    have h_weight : ∀ v : NumberField.InfinitePlace E,
        (-(liftWeightAt (κ v) halfGap (b + 1) + liftWeightAt (κ v) halfGap (a + 1) : ℤ)) =
          -((liftWeightAt (κ v) halfGap 0 + (a + 1) * (2 * halfGap) : ℕ) : ℤ) +
          -((liftWeightAt (κ v) halfGap 0 + (b + 1) * (2 * halfGap) : ℕ) : ℤ) := by
      intro v
      simp only [liftWeightAt, shiftedWeightAt, Nat.cast_add, Nat.cast_mul]
      ring
    simpa only [← zpow_add, h_weight, Pi.add_apply, Nat.cast_add, Nat.cast_one]
      using! h_a.mul h_b
  tamePart_eq_one := by
    intro w hw
    have h_nat : (a + 1 + (b + 1) : ℤ) = ((a + 1 + (b + 1) : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_one]
    rw [h_nat, zpow_natCast, Pi.pow_apply, hOff w hw, one_pow]
  z_mem := ⟨ht, le_rfl⟩
  le_negWeight v := by
    have h_w : halfGap ≤ liftWeightAt (κ v) halfGap (b + 1) := by
      rw [liftWeightAt, shiftedWeightAt, Nat.add_mul, one_mul]
      omega
    exact h_half.trans (h_w.trans (Nat.le_add_right _ _))
  negWeight_le := h_cap

/-- The ratio for a turn is ramified when the critical pair has the product
character of the two stages and is evaluated at the prescribed point. -/
lemma isRamifiedRatio_turnRatio {E : Type} [Field E] [CMType E] [WeilData E]
    {levelModulus m t i j : ℕ} {allowed : Set (FinPlace E)} {weightUpper : ℝ}
    (χ₀ χ : AutChar E) (gap : ℕ)
    (p : ClassField.CriticalPair E allowed t weightUpper) (h_ram : p.IsRamified)
    (hz : p.z = t)
    (h_char : p.character = untwistedLiftChar χ₀ χ gap (i + 1) * untwistedLiftChar χ₀ χ gap (j + 1))
    (hj : j < m) :
    ClassField.IsRamifiedRatio allowed t weightUpper (turnRatio (levelModulus := levelModulus) (m := m)
      χ₀ χ gap allowed t i j) := by
  refine ⟨p, ⟨j + 1, Nat.succ_pos j, hj⟩, h_ram, fun ϑ ↦ ?_⟩
  rw [hz, h_char]
  rfl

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
/-- The half-rank adjustments on two sides of a square combine to the rank twist
of the product of the lift characters. The tame twist occurs on the vertical side. -/
private lemma liftChar_mul_liftChar_eq_rankTwist {E : Type} [Field E] [CMType E] [WeilData E]
    {levelModulus m : ℕ} (χ₀ χ : AutChar E) (gap : ℕ)
    (ϑ : ClassField.MFoldTwist E levelModulus m) (z : Bool) (a b : ℕ)
    (p q n : Type) [Fintype p] [Fintype q] [Fintype n]
    (h_half : (card p + (!z).toNat) / 2 + (card q + z.toNat) / 2 = card n / 2) :
    (liftChar χ₀ χ gap (bif z then ϑ.pow (a + 1) else ClassField.TameChar.one) (a + 1) *
        WeilData.upsilonU1 ^ ((card p + (!z).toNat) / 2)) *
      (liftChar χ₀ χ gap (bif !z then ϑ.pow (b + 1) else ClassField.TameChar.one) (b + 1) *
        WeilData.upsilonU1 ^ ((card q + z.toNat) / 2)) =
      rankTwist (untwistedLiftChar χ₀ χ gap (a + 1) * untwistedLiftChar χ₀ χ gap (b + 1) *
        ϑ.toAutChar ^ ((if z then a else b) + 1)) n := by
  rw [rankTwist, ← h_half]
  cases z
  all_goals
    simp only [liftChar_eq, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false,
      Bool.toNat_true, Bool.toNat_false, ite_true, ite_false, Bool.false_eq_true]
    simp only [ClassField.TameChar.pow_toAutChar]
    simp only [ClassField.MFoldTwist.toAutChar, ClassField.Twist.toAutChar,
      ClassField.TameChar.toAutChar, pow_add]
    ac_rfl

open Fintype in
/-- The same bound on the two corner ranks gives a bound for the rank of their
orthogonal sum in terms of the lift weights and its number of negative signs. -/
private lemma card_sum_le_of_liftWeights {n n' : Type} [Fintype n] [Fintype n']
    (s : n → ℤˣ) (s' : n' → ℤˣ) (κ halfGap a b R : ℕ)
    (h_left : card n ≤ 2 * R) (h_right : card n' ≤ 2 * R) (hR : R ≤ halfGap) :
    (card (n ⊕ n') : ℤ) ≤
      2 * ((liftWeightAt κ halfGap (b + 1) + liftWeightAt κ halfGap (a + 1) : ℕ) : ℤ) +
        2 * (negCount (Sum.elim s s') : ℤ) := by
  have h_weight (i : ℕ) : halfGap ≤ liftWeightAt κ halfGap (i + 1) := by
    rw [liftWeightAt, shiftedWeightAt, Nat.add_mul, one_mul]
    omega
  have h_a := h_weight a
  have h_b := h_weight b
  simp only [Fintype.card_sum, negCount_sumElim, Nat.cast_add]
  grw [h_left, h_right, hR]
  omega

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
  have h_dep : DependsOn
      (fun (S : GridEdgeTuple 𝔪.ResidueRing ι) (_ : Matrix Empty (ι (z, a + 1, b)) 𝔪.ResidueRing) ↦
        (pathMap S q F, l S ∘ₗ pathMap S r)) (w : Set (GridNode × GridNode)) := fun S S' h ↦ by
    have h_map {i j i' j' : ℕ} (p : GridPath i j i' j') (hp : p.edges z ⊆ w) :
        pathMap S p = pathMap S' p :=
      gridPathFormMap_congr (z := z) V κ
        (fun i j ↦ down i j (S (columnEdge z i j))) (fun i j ↦ right i j (S (rowEdge z i j)))
        (downMap' := fun i j ↦ down i j (S' (columnEdge z i j)))
        (rightMap' := fun i j ↦ right i j (S' (rowEdge z i j))) p
        (fun i j he ↦ congrArg (down i j) (h _ (hp he)))
        (fun i j he ↦ congrArg (right i j) (h _ (hp he)))
    simp only [h_map q hq, h_map r hr, hl h]
  have h_square : ∑ S ∈ gridTuplesOn 𝔪.ResidueRing ι (K.oldEdges w), Ψ' S * l S (pathMap S r (right a b
        (K.oldMatrix S).toRows₂ (down a b (K.oldMatrix S).toRows₁ (pathMap S q F)))) =
      C * ∑ S ∈ gridTuplesOn 𝔪.ResidueRing ι (K.newEdges w), Ψ S * l S (pathMap S r (down (a + 1) b
        (K.newMatrix S).toCols₂ (right a (b + 1) (K.newMatrix S).toCols₁ (pathMap S q F)))) := by
    simpa [card_congr of.symm] using h_turn.sum_eq_of_squareLaw h_match
      (fun i : (V a (b + 1)).Form (κ a (b + 1)) × ((V (a + 1) b).Form (κ (a + 1) b) →ₗ[ℂ] ℂ) ↦
        h_law i.1 i.2) h_dep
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

/-- `HasWeightZeroAndPowerTameSupport χ ω chosen powers` specifies weight zero,
tame part `ω` supported in `chosen` and support exactly `chosen` for each `ω ^ n`
with `n ∈ powers`. -/
structure HasWeightZeroAndPowerTameSupport {E : Type} [Field E] [CMType E]
    (χ : AutChar E) (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (chosen : Set (FinPlace E)) (powers : Set ℤ) : Prop where
  /-- The character has weight zero and tame part `ω`. -/
  hasWeight : χ.HasWeight 0 ω
  /-- The tame part is trivial at places outside `chosen`. -/
  eq_one_off : ∀ w ∉ chosen, ω w = 1
  /-- A specified power is nontrivial precisely at the places in `chosen`. -/
  pow_ne_one_iff : ∀ n ∈ powers, ∀ w, (ω ^ n) w ≠ 1 ↔ w ∈ chosen

/-- Restrict the exact support requirement to a subset of the powers. -/
lemma HasWeightZeroAndPowerTameSupport.mono_powers
    {E : Type} [Field E] [CMType E] {χ : AutChar E}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} {chosen : Set (FinPlace E)}
    {powers powers' : Set ℤ} (h : HasWeightZeroAndPowerTameSupport χ ω chosen powers)
    (h_subset : powers' ⊆ powers) : HasWeightZeroAndPowerTameSupport χ ω chosen powers' :=
  ⟨h.hasWeight, h.eq_one_off, fun n hn ↦ h.pow_ne_one_iff n (h_subset hn)⟩

/-- Every exponent obtained by adding two successive stage indices is
nonzero and has absolute value at most twice the path length. -/
lemma HasWeightZeroAndPowerTameSupport.turnPowers_of_two_mul_le
    {E : Type} [Field E] [CMType E] {χ : AutChar E}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} {chosen : Set (FinPlace E)}
    {m N : ℕ}
    (h : HasWeightZeroAndPowerTameSupport χ ω chosen {n : ℤ | n ≠ 0 ∧ n.natAbs ≤ N})
    (hN : 2 * m ≤ N) :
    HasWeightZeroAndPowerTameSupport χ ω chosen
      {n | ∃ i j : ℕ, i < m ∧ j < m ∧ n = (i + 1 + (j + 1) : ℤ)} := by
  refine h.mono_powers ?_
  rintro n ⟨i, j, hi, hj, rfl⟩
  exact ⟨by omega, by omega⟩

open Fintype in
/-- The exchange for the four sides of a square has coefficients whose absolute
values are the turn ratios up to a constant and a power of the modulus norm. -/
lemma exists_squareLaw_grid_hasAbsUpToNormPower
    {E A : Type} [Field E] [CMType E] [WeilData E] [Fintype A] [Nonempty A]
    {levelModulus m a b t baseRank finalRank halfGap e : ℕ} [NeZero e]
    {z : Bool} {ι : ℕ → ℕ → Type} [∀ i j, Fintype (ι i j)] [∀ i j, DecidableEq (ι i j)]
    {s : ∀ i j, ι i j → ℤˣ}
    (V : ∀ i j, Space E (ι i j) (s i j))
    (k : ∀ i j, Bool → GInf E (s i j) → ℂ)
    {χ₀ χ : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : ClassField.MFoldTwist E levelModulus m,
      IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (B : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (weight v) halfGap 0 : ℤ)) 1)
    (h_level : HasWeightZeroAndPowerTameSupport χ ω (Set.range chosen)
      {(a + 1 + (b + 1) : ℤ)})
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (ha : a < m) (hb : b < m)
    (h_weight : ∀ i ≤ m, ∀ v, (liftWeightAt (weight v) halfGap i : ℝ) ≤ 2 * B)
    (h_card : ∀ i j, card (ι i j) = baseRank + z.toNat + i * (t + z.toNat) + j * (t - z.toNat))
    (h_neg : ∀ i j, negCount (s i j) = (m - j + z.toNat) / 2)
    (h_few_neg : 2 * negCount (Sum.elim (s a (b + 1)) (s (a + 1) b)) + 2 ≤
      card (ι a (b + 1) ⊕ ι (a + 1) b))
    (h_card_le : ∀ i j, i ≤ m → j ≤ m → card (ι i j) ≤ 2 * finalRank)
    (h_finalRank : finalRank ≤ halfGap)
    (σ : ι a b ⊕ ι (a + 1) (b + 1) ≃ ι a (b + 1) ⊕ ι (a + 1) b)
    {Φ₁ : MvPolynomial (NumberField.InfinitePlace E × ι (a + 1) (b + 1) × ι a (b + 1)) ℂ}
    {Φ₂ : MvPolynomial (NumberField.InfinitePlace E × ι (a + 1) (b + 1) × ι (a + 1) b) ℂ}
    {Φ₁' : MvPolynomial (NumberField.InfinitePlace E × ι a (b + 1) × ι a b) ℂ}
    {Φ₂' : MvPolynomial (NumberField.InfinitePlace E × ι (a + 1) b × ι a b) ℂ} :
    let S (ϑ : ClassField.MFoldTwist E levelModulus m) := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)
    let M (ϑ : ClassField.MFoldTwist E levelModulus m) := (S ϑ).levelModulus e
    let A (ϑ : ClassField.MFoldTwist E levelModulus m) (n : Type) [Fintype n] :=
      liftChar χ₀ χ (2 * halfGap) (bif z then ϑ.pow (a + 1) else
        (1 : ClassField.Twist E levelModulus).toTameChar) (a + 1) *
        WeilData.upsilonU1 ^ ((card n + (!z).toNat) / 2)
    let A' (ϑ : ClassField.MFoldTwist E levelModulus m) (n : Type) [Fintype n] :=
      liftChar χ₀ χ (2 * halfGap) (bif !z then ϑ.pow (b + 1) else
        (1 : ClassField.Twist E levelModulus).toTameChar) (b + 1) *
        WeilData.upsilonU1 ^ ((card n + (!!z).toNat) / 2)
    IsEdgeFamily A' (k (a + 1) b) (k (a + 1) (b + 1)) false Φ₂ →
    IsEdgeFamily A (k a (b + 1)) (k (a + 1) (b + 1)) true Φ₁ →
    IsEdgeFamily A (k a b) (k (a + 1) b) true Φ₂' →
    IsEdgeFamily A' (k a b) (k a (b + 1)) false Φ₁' →
    ∃ (κ : ℂ) (c : ClassField.MFoldTwist E levelModulus m → ℂˣ),
      ClassField.HasAbsUpToSomeNormPower (fun ϑ : ClassField.MFoldTwist E levelModulus m ↦ ϑ.normQ)
        (fun ϑ ↦ c ϑ)
        (if z then turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) (Set.range chosen) t b a
          else turnRatio χ₀ χ (2 * halfGap) (Set.range chosen) t a b) ∧
      ∀ (ϑ : ClassField.MFoldTwist E levelModulus m) (f : (V a (b + 1)).Form (k a (b + 1) true))
        (l : (V (a + 1) b).Form (k (a + 1) b true) →ₗ[ℂ] ℂ),
        SquareLaw (gridEdgeResidueCharacter (M ϑ) (gridLiftTamePart ω ϑ.tamePart) (columnEdge z a b) *
          gridEdgeResidueCharacter (M ϑ) (gridLiftTamePart ω ϑ.tamePart) (rowEdge z a b))⁻¹ σ (κ / c ϑ)
          (fun x : Matrix (ι (a + 1) (b + 1)) (ι a (b + 1) ⊕ ι (a + 1) b) (M ϑ).ResidueRing ↦
            l (modTransposedLift (V (a + 1) b) (V (a + 1) (b + 1)) (A' ϑ) Φ₂
              (Pi.single x.toCols₂ 1) (k (a + 1) (b + 1) true) (k (a + 1) b true)
              (modLift (V a (b + 1)) (V (a + 1) (b + 1)) (A ϑ) Φ₁
                (Pi.single x.toCols₁ 1) (k a (b + 1) true) (k (a + 1) (b + 1) true) f)))
          (fun y : Matrix (ι a (b + 1) ⊕ ι (a + 1) b) (ι a b) (M ϑ).ResidueRing ↦
            l (modLift (V a b) (V (a + 1) b) (A ϑ) Φ₂'
              (Pi.single y.toRows₂ 1) (k a b true) (k (a + 1) b true)
              (modTransposedLift (V a b) (V a (b + 1)) (A' ϑ) Φ₁'
                (Pi.single y.toRows₁ 1) (k a (b + 1) true) (k a b true) f))) := by
  intro S M liftA liftB h₂ h₁ h₂' h₁'
  let (ϑ : ClassField.MFoldTwist E levelModulus m) : Nonempty (S ϑ).ChosenIndex :=
    inferInstanceAs (Nonempty A)
  let pair := squarePair halfGap t a b (Set.range chosen) (4 * B) h₀ h_level.hasWeight h_level.eq_one_off
    ht h_half (by
      intro v
      have h_a := h_weight (a + 1) ha v
      have h_b := h_weight (b + 1) hb v
      push_cast
      linarith)
  have h_pair_ram : pair.IsRamified := h_level.pow_ne_one_iff _ (by simp)
  let n : Set.Icc 1 m :=
    ⟨(if z then a else b) + 1, Nat.succ_pos _, Nat.succ_le_of_lt (by
      cases z
      · exact hb
      · exact ha)⟩
  have h_character : pair.character =
      untwistedLiftChar χ₀ χ (2 * halfGap) (a + 1) *
        untwistedLiftChar χ₀ χ (2 * halfGap) (b + 1) := rfl
  have h_eval : pair.z = t := rfl
  have h_signs : negCount (Sum.elim (s a (b + 1)) (s (a + 1) b)) =
      negCount (s (a + 1) (b + 1)) + negCount (s a b) := by
    simp only [negCount_sumElim, h_neg]
  have h_rank : card (ι (a + 1) (b + 1)) = card (ι a b) + 2 * t := by
    cases z <;> simp [h_card, Nat.add_mul, Nat.mul_add] <;> omega
  have h_ratio : (fun ϑ : ClassField.MFoldTwist E levelModulus m ↦
      let ξ := ClassField.TameChar.pow ϑ.toTameChar n
      pair.character.lValueNormRatioProd ξ.toAutChar (Set.range chosen) ξ.Q pair.z) =
      if z then turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) (Set.range chosen) t b a
        else turnRatio χ₀ χ (2 * halfGap) (Set.range chosen) t a b := by
    funext ϑ
    cases z <;> simp [h_character, h_eval, n, turnRatio,
      mul_comm (untwistedLiftChar χ₀ χ (2 * halfGap) (b + 1))]
  have h_chars (ϑ : ClassField.MFoldTwist E levelModulus m) {p q : Type} [Fintype p] [Fintype q]
      (hpq : card p + card q = card (ι a (b + 1)) + card (ι (a + 1) b)) :
      liftA ϑ p * liftB ϑ q = rankTwist ((pair.character * ϑ.toAutChar ^ n.val)⁻¹)⁻¹
        (ι a (b + 1) ⊕ ι (a + 1) b) := by
    have h_ranks : (card p + (!z).toNat) / 2 + (card q + z.toNat) / 2 =
        card (ι a (b + 1) ⊕ ι (a + 1) b) / 2 := by
      cases z <;> simp [card_sum, h_card, Nat.add_mul, Nat.mul_add] at hpq ⊢ <;> omega
    have h_one : (1 : ClassField.Twist E levelModulus).toTameChar = ClassField.TameChar.one := rfl
    simpa only [liftA, liftB, inv_inv, h_character, n, h_one, Bool.not_not] using
      liftChar_mul_liftChar_eq_rankTwist χ₀ χ (2 * halfGap) ϑ z a b p q
        (ι a (b + 1) ⊕ ι (a + 1) b) h_ranks
  obtain ⟨C, κ, h_square⟩ :=
    one_square_identity_of_isEdgeFamily (V a b) (V (a + 1) (b + 1)) (V a (b + 1)) (V (a + 1) b)
      h₂ h₁ h₂' h₁' σ h_signs t h_rank h_few_neg
      (fun τ ↦ card_sum_le_of_liftWeights (s a (b + 1)) (s (a + 1) b)
        (weight τ) halfGap a b finalRank
        (h_card_le a (b + 1) ha.le hb) (h_card_le (a + 1) b ha hb.le) h_finalRank)
      (fun ϑ ↦ ClassField.CriticalPair.isTameFor_inv_mul_pow pair h_pair_ram
        (S ϑ) rfl e n ϑ Subtype.range_coe) h_chars
  choose c hc_ne hc_norm h_law using h_square
  refine ⟨κ, fun ϑ ↦ Units.mk0 (c ϑ) (hc_ne ϑ), ?_, fun ϑ f l ↦ ?_⟩
  · have h_places (ϑ : ClassField.MFoldTwist E levelModulus m) :
        (M ϑ).places = Set.range chosen ∪ (ϑ.Q : Set (FinPlace E)) := by
      rw [Weil.Rows.places_levelModulus]
      ext w
      constructor
      · rintro ⟨i | i, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr i.property
      · rintro (⟨i, rfl⟩ | hw)
        · exact ⟨.inl i, rfl⟩
        · exact ⟨.inr ⟨w, hw⟩, rfl⟩
    have h_disjoint (ϑ : ClassField.MFoldTwist E levelModulus m) :
        Disjoint (Set.range chosen) (ϑ.Q : Set (FinPlace E)) := by
      refine Set.disjoint_left.2 ?_
      rintro w ⟨i, rfl⟩ hw
      have h_eq : (Sum.inl i : A ⊕ ↥ϑ.Q) = Sum.inr ⟨chosen i, hw⟩ := (apart ϑ).injective rfl
      cases h_eq
    simpa only [h_ratio, Units.val_mk0] using
      (Exists.intro _ (ClassField.CriticalPair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd pair n
        M h_places (Set.finite_range chosen) h_disjoint (c := c) (C := C) hc_norm) :
        ClassField.HasAbsUpToSomeNormPower (fun ϑ : ClassField.MFoldTwist E levelModulus m ↦ ϑ.normQ) _ _)
  · rw [gridEdgeResidueCharacter_columnEdge_mul_rowEdge]
    exact h_law ϑ f l

end ThetaLift

end
