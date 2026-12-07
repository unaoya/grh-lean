module

public import KeyTheorems.ChainVolume.AuxiliaryForms.ReindexedLineKernelWeights
public import KeyTheorems.ChainVolume.AuxiliaryForms.TurnPeriodTransfer
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.Weil.DualPair.Flip
import all KeyTheorems.ChainVolume.AuxiliaryForms.ReindexedLineKernelWeights

/-!
# The kernel identity for a diagonal turn

A turn on the diagonal replaces the node `(j, j)` of a path through the two grids by
`(j + 1, j + 1)`. A seesaw moves the period to the space `S = Ỹ^(j+1)_j = Y^(j+1)_j` common to both
paths, where the line contributes a theta kernel. There the line is reversed and the two maps are
exchanged, and a second seesaw moves the period on. This proves the period identity for that one turn.

## Main definitions and results

* `ThetaLift.diagonalLinePeriod_proportional_of_columnPeriod`,
  `ThetaLift.rowPeriod_mem_span_of_diagonalLinePeriod`: the two seesaws.
* `Weil.lineFlipFactor_single_spec`: reversing the line.

Notions from other files:
* `D.gridSpace 0 false a b` is the space `Y^a_b` and `D.gridSpace 0 true a b` is `Ỹ^b_a`; their
  bases are indexed by `D.GridIndex`.
* `modKernel S T a b 𝔪 Ψ p` is the theta kernel of the pair `(S, T)` with characters `a`, `b` of
  `[U(1)]`, for a function `Ψ` on matrices modulo `𝔪` and a polynomial `p`. On a space of rank `k`
  the character `a` gives the splitting character `ClassField.AutChar.spaceChar`, the base change of `a`
  times `υ ^ (-k)`.
* `D.GridForm false a b` holds the conjugate forms on `Y^a_b`, and `D.GridForm true a b` the forms
  on `Ỹ^b_a`. In sums over tuples of matrices, one for each edge, the letter `S` names the tuple.
* `ThetaLift.GridPeriodProportionalTo gridPeriod Γ Ψ Ξ`, written `Ψ ∝ Ξ`: the periods of `Ψ` on the path `Γ` are multiples of `Ξ`
  by numbers that depend neither on the twist nor on the forms.
* `ThetaLift.TransfersGridPeriods · · · Γ' Γ k c F`: path data `Ψ'` on `Γ'` give path data `Ψ` on `Γ`, with the bound for
  the number of roots of unity in a value multiplied by `k`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`.
* `ClassField.HasAbsUpToSomeNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) c f`: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²`, with `Q` the modulus of the twist `ϑ`
  and with `C`, `k` independent of `ϑ`.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

namespace Exchange
open Exchange
end Exchange

@[expose] public section


open Rows

open Exchange

noncomputable section

namespace ThetaLift.GridCorner

open Fintype Finset Matrix

/-- `atDiagonal matching diagonal j` uses the preserved nodes `(false, j, j + 1)` and
`(true, j, j + 1)`, with the lower and upper diagonal nodes at `j` and `j + 1`.
The lower and upper extensions each add one line, and the second preserved node uses
the supplied matching. -/
abbrev atDiagonal {ι : GridNode → Type}
    (matching : ∀ j, ι (false, j + 1, j) ≃ ι (true, j, j + 1))
    (diagonal : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j)) (j : ℕ) :
    GridCorner ι (ι (false, j + 1, j)) Unit where
  low := (false, j, j)
  lowExt := (true, j, j)
  fst := (false, j, j + 1)
  snd := (true, j, j + 1)
  high := (false, j + 1, j + 1)
  highExt := (true, j + 1, j + 1)
  sndEquiv := matching j
  lowEquiv := diagonal j
  highEquiv := diagonal (j + 1)

/-- The matching character on a diagonal corner is the inverse product of its edge characters. -/
lemma matchingCharacter_atDiagonal
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    (matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1))
    (diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i)) (j : ℕ)
    (M : Modulus E) (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ) :
    let χ := gridEdgeResidueCharacter M tame
    (GridCorner.atDiagonal matching diagonal j).matchingCharacter χ =
      (χ (columnEdge false j j) * χ (rowEdge false j j))⁻¹ := by
  simp [GridCorner.matchingCharacter, gridEdgeResidueCharacter, IsGridVerticalEdge]

/-- The two halves of the diagonal path avoid the replaced nodes. At the lower diagonal points
the group action can be updated by an arbitrary matrix and its extension by one. -/
lemma isTurn_atDiagonal {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] {m j : ℕ} (hj : j < m)
    (M : Modulus E) (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ)
    (level : ∀ z, Subgroup (GL (ι (z, 0, m)) M.ResidueRing))
    (matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1))
    (diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i))
    (q : Bool → GridPath 0 m j (j + 1)) :
    (atDiagonal matching diagonal j).IsTurn
      (gridLevelAndDiagonalGroup m level (fun i ↦ blockInlGL (diagonal i)))
      (gridEdgeResidueCharacter M tame) ((q false).edges false ∪ (q true).edges true) where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem := by
    rintro ⟨u, v⟩ he
    dsimp only [atDiagonal]
    grind [→ GridPath.eq_and_le_of_mem_edges, Prod.le_def]
  vertical := by simp [IsGridVerticalEdge]
  edgeChar_fst := by simp [gridEdgeResidueCharacter, IsGridVerticalEdge]
  edgeChar_snd := by simp [gridEdgeResidueCharacter, IsGridVerticalEdge]
  apply_highExt _ := fun ⟨_, h_diag⟩ ↦ h_diag (j + 1)
  updateLow_spec g hg k := by
    obtain ⟨h_end, h_diag⟩ := hg
    dsimp only [atDiagonal, GridCorner.updateLow]
    refine ⟨⟨fun z ↦ ?_, fun i ↦ ?_⟩, by simp, by simp, fun p hp hp' ↦ ?_⟩
    · have h_ne (b : Bool) : (z, 0, m) ≠ (b, j, j) := by grind
      rw [Function.update_of_ne (h_ne false), Function.update_of_ne (h_ne true)]
      exact h_end z
    · obtain rfl | ha := eq_or_ne i j
      · simp
      · simpa [ha] using h_diag i
    · rw [Function.update_of_ne hp, Function.update_of_ne hp']

/-- A diagonal turn preserves the matching condition and grows the root count
by at most the vector count at a bound for the middle rank. -/
lemma isGridPathDatum_turned_atDiagonal
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] {m j bound N : ℕ} (hj : j < m)
    (M : Modulus E) (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ)
    (level : ∀ z, Subgroup (GL (ι (z, 0, m)) M.ResidueRing))
    (matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1))
    (diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i))
    (q : Bool → GridPath 0 m j (j + 1))
    (σ : ι (false, j, j) ⊕ ι (false, j + 1, j + 1) ≃ ι (false, j, j + 1) ⊕ ι (false, j + 1, j))
    (ψ : AddChar M.ResidueRing ℂ) (h_rank : Fintype.card (ι (false, j + 1, j)) ≤ bound)
    {Ψ' : GridEdgeTuple M.ResidueRing ι → ℂ}
    (h_datum : IsGridPathDatum (gridLevelAndDiagonalGroup m level (fun i ↦ blockInlGL (diagonal i)))
      (gridEdgeResidueCharacter M tame) N (TwoGridPath.downPath q).edges Ψ') :
    let corner := GridCorner.atDiagonal matching diagonal j
    let χ := gridEdgeResidueCharacter M tame
    let Ψ := corner.turned (corner.matchingCharacter χ) σ ψ Ψ'
    IsGridPathDatum (gridLevelAndDiagonalGroup m level (fun i ↦ blockInlGL (diagonal i)))
      χ (vectorCountBound M.ResidueRing bound * N) (TwoGridPath.rightPath q).edges Ψ ∧
      ∀ S v', AreMatched ⊤ σ (corner.matchingCharacter χ)
        (fun X ↦ Ψ (corner.newTuple S X v')) (corner.columnFourier ψ Ψ' S v') := by
  dsimp only
  simp only [TwoGridPath.edges_downPath, TwoGridPath.edges_rightPath] at h_datum ⊢
  have h_turn := isTurn_atDiagonal hj M tame level matching diagonal q
  obtain ⟨h_data, h_match⟩ := h_turn.isGridPathDatum_turned_atModulus M h_datum σ ψ
  exact ⟨h_data.mono (Nat.mul_le_mul_right _
    (card_column_le_vectorCountBound (R := M.ResidueRing) (I := ι (false, j + 1, j)) h_rank)), h_match⟩

section PeriodSums

open Space

variable {E n m R B T U : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [CommRing R] [Fintype R]
  {ι : GridNode → Type} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  {s : n → ℤˣ} {t : m → ℤˣ} {V : Space E n s} {W : Space E m t}
  {k : Bool → GInf E s → ℂ} {d : Bool} {κ : GInf E t → ℂ}
  (corner : GridCorner ι B T) (edges : Finset (GridNode × GridNode))
  (hk : IsConjKernelPair k) (z : GInf E t)

/-- `corner.columnPeriodSum … = ∑ S ∈ gridTuplesOn R ι (corner.oldEdges edges),
Ψ S * periodPairing hk (column (corner.oldColumn S)) z (rightForm S)
(oldMove (corner.oldMatrix S) (leftForm S))` sums the periods on the column path. -/
def columnPeriodSum (column : Matrix B T R → V.ModerateWeight W)
    (leftForm : GridEdgeTuple R ι → U) (rightForm : GridEdgeTuple R ι → V.Form (k d))
    (oldMove : Matrix (ι corner.fst ⊕ B) (ι corner.low) R → U → W.Form κ)
    (Ψ : GridEdgeTuple R ι → ℂ) : ℂ :=
  ∑ S ∈ gridTuplesOn R ι (corner.oldEdges edges), Ψ S *
    periodPairing hk (column (corner.oldColumn S)) z (rightForm S)
      (oldMove (corner.oldMatrix S) (leftForm S))

/-- `corner.columnPeriodSum … = ∑ S ∈ gridTuplesOn R ι (corner.oldEdges edges),
Ψ S * periodPairing hk (column (corner.oldColumn S)) z (rightForm S)
(oldMove (corner.oldMatrix S) (leftForm S))`. -/
private lemma columnPeriodSum_def (column : Matrix B T R → V.ModerateWeight W)
    (leftForm : GridEdgeTuple R ι → U) (rightForm : GridEdgeTuple R ι → V.Form (k d))
    (oldMove : Matrix (ι corner.fst ⊕ B) (ι corner.low) R → U → W.Form κ)
    (Ψ : GridEdgeTuple R ι → ℂ) :
    corner.columnPeriodSum edges hk z column leftForm rightForm oldMove Ψ =
      ∑ S ∈ gridTuplesOn R ι (corner.oldEdges edges), Ψ S *
        periodPairing hk (column (corner.oldColumn S)) z (rightForm S)
          (oldMove (corner.oldMatrix S) (leftForm S)) := rfl

/-- `corner.rowPeriodSum … = ∑ S ∈ gridTuplesOn R ι (corner.newEdges edges),
Ψ S * periodPairing hk (row (corner.newRow S)) z (rightForm S)
(newMove (corner.newMatrix S) (leftForm S))` sums the periods on the row path. -/
def rowPeriodSum (row : Matrix T B R → V.ModerateWeight W)
    (leftForm : GridEdgeTuple R ι → U) (rightForm : GridEdgeTuple R ι → V.Form (k d))
    (newMove : Matrix (ι corner.high) (ι corner.fst ⊕ B) R → U → W.Form κ)
    (Ψ : GridEdgeTuple R ι → ℂ) : ℂ :=
  ∑ S ∈ gridTuplesOn R ι (corner.newEdges edges), Ψ S *
    periodPairing hk (row (corner.newRow S)) z (rightForm S)
      (newMove (corner.newMatrix S) (leftForm S))

/-- `corner.rowPeriodSum … = ∑ S ∈ gridTuplesOn R ι (corner.newEdges edges),
Ψ S * periodPairing hk (row (corner.newRow S)) z (rightForm S)
(newMove (corner.newMatrix S) (leftForm S))`. -/
private lemma rowPeriodSum_def (row : Matrix T B R → V.ModerateWeight W)
    (leftForm : GridEdgeTuple R ι → U) (rightForm : GridEdgeTuple R ι → V.Form (k d))
    (newMove : Matrix (ι corner.high) (ι corner.fst ⊕ B) R → U → W.Form κ)
    (Ψ : GridEdgeTuple R ι → ℂ) :
    corner.rowPeriodSum edges hk z row leftForm rightForm newMove Ψ =
      ∑ S ∈ gridTuplesOn R ι (corner.newEdges edges), Ψ S *
        periodPairing hk (row (corner.newRow S)) z (rightForm S)
          (newMove (corner.newMatrix S) (leftForm S)) := rfl

end PeriodSums

section DiagonalPeriodSums

open Space

variable {E n n' R U D : Type} [Field E] [CMType E] [CommRing R] [Fintype R]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ι : GridNode → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {m j : ℕ}
  (q : Bool → GridPath 0 m j (j + 1))
  (matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1))
  (diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i))
  {s : n → ℤˣ} {s' : n' → ℤˣ} {V : Space E n s} {W : Space E n' s'}
  {k : Bool → GInf E s → ℂ} {d : Bool} {κ : GInf E s' → ℂ}
  (hk : IsConjKernelPair k) (z : GInf E s')

/-- The old diagonal path reads the line and the lifted form from the two blocks
of the upper column matrix. The lower column acts on the arriving form. -/
lemma columnPeriodSum_eq_sum_downPath
    (column : Matrix (ι (false, j + 1, j)) Unit R → V.ModerateWeight W)
    (leftForm : GridEdgeTuple R ι → U) (rightForm : GridEdgeTuple R ι → V.Form (k d))
    (down : Matrix (ι (false, j, j + 1)) (ι (false, j, j)) R → U → D)
    (lift : Matrix (ι (false, j + 1, j)) (ι (false, j, j)) R → D → W.Form κ)
    (Ψ : GridEdgeTuple R ι → ℂ) :
    (atDiagonal matching diagonal j).columnPeriodSum ((q false).edges false ∪ (q true).edges true)
        hk z column leftForm rightForm (fun Y f ↦ lift Y.toRows₂ (down Y.toRows₁ f)) Ψ =
      ∑ S ∈ gridTuplesOn R ι (TwoGridPath.downPath q).edges, Ψ S *
        periodPairing hk
          (column ((S (columnEdge true j j)).submatrix (matching j) (diagonal j)).toCols₂)
          z (rightForm S)
          (lift ((S (columnEdge true j j)).submatrix (matching j) (diagonal j)).toCols₁
            (down (S (columnEdge false j j)) (leftForm S))) := by
  rw [columnPeriodSum_def, TwoGridPath.edges_downPath]
  rfl

/-- The new diagonal path reads the line and the lifted form from the two blocks
of the upper row matrix. The lower row acts on the arriving form. -/
lemma rowPeriodSum_eq_sum_rightPath
    (row : Matrix Unit (ι (false, j + 1, j)) R → V.ModerateWeight W)
    (leftForm : GridEdgeTuple R ι → U) (rightForm : GridEdgeTuple R ι → V.Form (k d))
    (lift : Matrix (ι (false, j + 1, j + 1)) (ι (false, j, j + 1)) R → U → D)
    (down : Matrix (ι (false, j + 1, j + 1)) (ι (false, j + 1, j)) R → D → W.Form κ)
    (Ψ : GridEdgeTuple R ι → ℂ) :
    (atDiagonal matching diagonal j).rowPeriodSum ((q false).edges false ∪ (q true).edges true)
        hk z row leftForm rightForm (fun X f ↦ down X.toCols₂ (lift X.toCols₁ f)) Ψ =
      ∑ S ∈ gridTuplesOn R ι (TwoGridPath.rightPath q).edges, Ψ S *
        periodPairing hk
          (row ((S (rowEdge true j (j + 1))).submatrix (diagonal (j + 1)) (matching j)).toRows₂)
          z (rightForm S)
          (down ((S (rowEdge true j (j + 1))).submatrix (diagonal (j + 1)) (matching j)).toRows₁
            (lift (S (rowEdge false j (j + 1))) (leftForm S))) := by
  rw [rowPeriodSum_def, TwoGridPath.edges_rightPath]
  rfl

end DiagonalPeriodSums

end ThetaLift.GridCorner

namespace ThetaLift.GridCorner.IsTurn

open Finset Function Matrix Space

/-- Fourier reversal of the line and the square law give the corresponding relation between
the sums of periods on the two paths. The two arriving forms depend only on the common edges. -/
private lemma periodPairing_sum_eq_of_columnFourier_and_squareLaw
    {E n m R B T U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R] [Fintype R]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {ι : GridNode → Type} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {corner : GridCorner ι B T} {G : Subgroup (GridNodeFamily R ι)}
    {χ : GridNode × GridNode → MulChar R ℂ} {edges : Finset (GridNode × GridNode)}
    (h_turn : corner.IsTurn G χ edges)
    {s : n → ℤˣ} {t : m → ℤˣ} {V : Space E n s} {W : Space E m t}
    {k : Bool → GInf E s → ℂ} {d : Bool} {κ : GInf E t → ℂ}
    (hk : IsConjKernelPair k) (z : GInf E t)
    (column : Matrix B T R → V.ModerateWeight W)
    (row : Matrix T B R → V.ModerateWeight W)
    (leftForm : GridEdgeTuple R ι → U) (rightForm : GridEdgeTuple R ι → V.Form (k d))
    (newMove : Matrix (ι corner.high) (ι corner.fst ⊕ B) R → U → W.Form κ)
    (oldMove : Matrix (ι corner.fst ⊕ B) (ι corner.low) R → U → W.Form κ)
    (h_left : DependsOn leftForm (↑edges : Set (GridNode × GridNode)))
    (h_right : DependsOn rightForm (↑edges : Set (GridNode × GridNode)))
    {Ψ Ψ' : GridEdgeTuple R ι → ℂ} {ψ : AddChar R ℂ} {c C : ℂ}
    {σ : ι corner.low ⊕ ι corner.high ≃ ι corner.fst ⊕ B}
    (h_compare : ∀ v v', (row v').comparisonMap = (column v).comparisonMap)
    (h_line : ∀ v g, (column v).weightFn g =
      c * ∑ v', ψ (v' * v).trace * (row v').weightFn g)
    (h_law : ∀ (f : U) (l : W.Form κ →ₗ[ℂ] ℂ),
      SquareLaw (corner.matchingCharacter χ) σ C
        (fun X ↦ l (newMove X f)) (fun Y ↦ l (oldMove Y f)))
    (h_match : ∀ S v', AreMatched ⊤ σ (corner.matchingCharacter χ)
      (fun X ↦ Ψ (corner.newTuple S X v')) (corner.columnFourier ψ Ψ' S v')) :
    corner.columnPeriodSum edges hk z column leftForm rightForm oldMove Ψ' =
      c * (C * corner.rowPeriodSum edges hk z row leftForm rightForm newMove Ψ) := by
  rw [columnPeriodSum_def, rowPeriodSum_def]
  let last (S : GridEdgeTuple R ι) (v' : Matrix T B R) : W.Form κ →ₗ[ℂ] ℂ :=
    periodPairing hk (row v') z (rightForm S)
  have h_last : DependsOn last (↑edges : Set (GridNode × GridNode)) := by
    intro S S' h
    simp only [last, h_right h]
  have h_square := h_turn.toHasDisjointTurnEdges.sum_eq_of_transported_forms
    leftForm last newMove (fun Y f ↦ c • oldMove Y f) h_left h_last h_match
    (fun f l ↦ by simpa only [map_smul, smul_eq_mul] using (h_law f l).const_mul c)
  calc
    _ = c * ∑ S ∈ gridTuplesOn R ι (corner.oldEdges edges), Ψ' S *
        ∑ v', ψ (v' * corner.oldColumn S).trace * last S v' (oldMove (corner.oldMatrix S) (leftForm S)) := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [periodPairing_eq_mul_sum hk (column (corner.oldColumn S)) row
        (h_compare _) (fun v' ↦ ψ (v' * corner.oldColumn S).trace)
        (h_line _) z (rightForm S) (oldMove (corner.oldMatrix S) (leftForm S)),
        mul_left_comm]
    _ = _ := by
      simpa only [map_smul, smul_eq_mul, mul_left_comm _ c, ← mul_sum, mul_assoc] using h_square

/-- At a diagonal turn, the arriving forms depend only on the two common path halves. -/
lemma periodPairing_sum_eq_of_diagonal_paths
    {E R : Type} [Field E] [CMType E] [WeilData E] [CommRing R] [Fintype R]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ} {m j : ℕ}
    {matching : ∀ i, ι (false, i + 1, i) ≃ ι (true, i, i + 1)}
    {diagonal : ∀ i, ι (false, i, i) ⊕ Unit ≃ ι (true, i, i)}
    {G : Subgroup (GridNodeFamily R ι)} {χ : GridNode × GridNode → MulChar R ℂ}
    (q : Bool → GridPath 0 m j (j + 1))
    (h_turn : (GridCorner.atDiagonal matching diagonal j).IsTurn G χ
      ((q false).edges false ∪ (q true).edges true))
    (V : ∀ z i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ z i j, Bool → GInf E (sign z i j) → ℂ)
    (down : ∀ z i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V z i (j + 1)).Form (κ z i (j + 1) true) →ₗ[ℂ] (V z i j).Form (κ z i j true))
    (right : ∀ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V z i j).Form (κ z i j true) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j true))
    (hk : IsConjKernelPair (κ true j (j + 1))) (z : GInf E (sign false (j + 1) j))
    (column : Matrix (ι (false, j + 1, j)) Unit R →
      (V true j (j + 1)).ModerateWeight (V false (j + 1) j))
    (row : Matrix Unit (ι (false, j + 1, j)) R →
      (V true j (j + 1)).ModerateWeight (V false (j + 1) j))
    (y : (V false 0 m).Form (κ false 0 m true)) (φ : (V true 0 m).Form (κ true 0 m true))
    {Ψ Ψ' : GridEdgeTuple R ι → ℂ} {ψ : AddChar R ℂ} {c C : ℂ}
    {σ : ι (false, j, j) ⊕ ι (false, j + 1, j + 1) ≃
      ι (false, j, j + 1) ⊕ ι (false, j + 1, j)}
    (h_compare : ∀ v v', (row v').comparisonMap = (column v).comparisonMap)
    (h_line : ∀ v g, (column v).weightFn g =
      c * ∑ v', ψ (v' * v).trace * (row v').weightFn g)
    (h_law : ∀ (f : (V false j (j + 1)).Form (κ false j (j + 1) true))
      (l : (V false (j + 1) j).Form (κ false (j + 1) j true) →ₗ[ℂ] ℂ),
      SquareLaw ((GridCorner.atDiagonal matching diagonal j).matchingCharacter χ) σ C
        (fun X : Matrix (ι (false, j + 1, j + 1)) (ι (false, j, j + 1) ⊕ ι (false, j + 1, j)) R ↦
          l (down false (j + 1) j X.toCols₂ (right false j (j + 1) X.toCols₁ f)))
        (fun Y : Matrix (ι (false, j, j + 1) ⊕ ι (false, j + 1, j)) (ι (false, j, j)) R ↦
          l (right false j j Y.toRows₂ (down false j j Y.toRows₁ f))))
    (h_match : ∀ S v', AreMatched ⊤ σ ((GridCorner.atDiagonal matching diagonal j).matchingCharacter χ)
      (fun X ↦ Ψ ((GridCorner.atDiagonal matching diagonal j).newTuple S X v'))
      ((GridCorner.atDiagonal matching diagonal j).columnFourier ψ Ψ' S v')) :
    let corner := GridCorner.atDiagonal matching diagonal j
    let edges := (q false).edges false ∪ (q true).edges true
    let leftForm S := (q false).formMap S false (V false) (κ false · · true) (down false) (right false) y
    let rightForm S := (q true).formMap S true (V true) (κ true · · true) (down true) (right true) φ
    corner.columnPeriodSum edges hk z column leftForm rightForm
        (fun Y f ↦ right false j j Y.toRows₂ (down false j j Y.toRows₁ f)) Ψ' =
      c * (C * corner.rowPeriodSum edges hk z row leftForm rightForm
        (fun X f ↦ down false (j + 1) j X.toCols₂ (right false j (j + 1) X.toCols₁ f)) Ψ) := by
  intro corner edges leftForm rightForm
  have h_dep (b : Bool) :
      DependsOn
        (fun S ↦ (q b).formMap S b (V b) (κ b · · true) (down b) (right b))
        ↑((q false).edges false ∪ (q true).edges true) := by
    intro S S' h
    exact (q b).formMap_congr b (V b) (κ b · · true) (down b) (right b)
      fun e he ↦ h e (by cases b <;> simp [he])
  exact h_turn.periodPairing_sum_eq_of_columnFourier_and_squareLaw (d := true)
    hk z column row leftForm rightForm
    (fun X f ↦ down false (j + 1) j X.toCols₂ (right false j (j + 1) X.toCols₁ f))
    (fun Y f ↦ right false j j Y.toRows₂ (down false j j Y.toRows₁ f))
    (fun _ _ h ↦ congrArg (fun a ↦ a y) (h_dep false h))
    (fun _ _ h ↦ congrArg (fun a ↦ a φ) (h_dep true h))
    h_compare h_line h_law h_match

end ThetaLift.GridCorner.IsTurn

/-- An extra rank at an odd node contributes the splitting character on a vertical edge. -/
private lemma ThetaLift.gridLiftChar_succ_of_odd_rank
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (base levelChar : AutChar E) (gap : ℕ) (ϑ : TameChar E level)
    (vertical : Bool) (j rank : ℕ) (hr : Odd rank) :
    gridLiftChar base levelChar gap ϑ vertical j (rank + 1) =
      gridLiftChar base levelChar gap ϑ vertical j rank *
        WeilData.upsilonU1 ^ vertical.toNat := by
  obtain ⟨u, hu⟩ := hr
  have h_exp : (rank + 1 + (!vertical).toNat) / 2 =
      (rank + (!vertical).toNat) / 2 + vertical.toNat := by
    cases vertical <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] <;> omega
  simp only [gridLiftChar, h_exp, pow_add, mul_assoc]

/-- Adding a line to an odd-rank space contributes the splitting character on a vertical edge. -/
lemma ThetaLift.gridLiftChar_card_sum_unit_of_odd
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    {n n' : Type} [Fintype n] [Fintype n']
    (base levelChar : AutChar E) (gap : ℕ) (ϑ : TameChar E level)
    (vertical : Bool) (j : ℕ) (e : n ⊕ Unit ≃ n') (h_odd : Odd (Fintype.card n)) :
    gridLiftChar base levelChar gap ϑ vertical j (Fintype.card n') =
      gridLiftChar base levelChar gap ϑ vertical j (Fintype.card n) *
        WeilData.upsilonU1 ^ vertical.toNat := by
  have h_card := (Fintype.card_congr e).symm
  rw [Fintype.card_sum, Fintype.card_unit] at h_card
  rw [h_card]
  exact gridLiftChar_succ_of_odd_rank base levelChar gap ϑ vertical j _ h_odd

/-- The two seesaws turn a comparison of line periods into a transfer of path
periods. Dividing by the square-law scalar and multiplying by the line scalar
combines to division by their quotient. -/
lemma ThetaLift.TransfersGridPeriods.of_column_row_comparison
    {m : ℕ} {T X A : Type*} {F : T → Type*} {Point : TwoGridPath m → Type*}
    {admissible : (θ : T) → TwoGridPath m → ℕ → F θ → Prop}
    {period : (Γ : TwoGridPath m) → ((θ : T) → F θ) → Point Γ → X → ℂ}
    {twist : X → T} {Γ' Γ : TwoGridPath m} {k : T → ℕ}
    {c line : T → ℂˣ} (κ : ℂ) {transfer : ((θ : T) → F θ) → ((θ : T) → F θ)}
    (column row : ((θ : T) → F θ) → A → X → ℂ)
    (h_column : ∀ Ψ' Ξ, (∀ a, ∃ β : ℂ, ∀ x, column Ψ' a x = β * Ξ x) →
      GridPeriodProportionalTo period Γ' Ψ' Ξ)
    (h_row : ∀ Ψ Ξ, GridPeriodProportionalTo period Γ Ψ Ξ →
      ∀ a, ∃ β : ℂ, ∀ x, row Ψ a x = β * Ξ x)
    (h_turn : ∀ (N : T → ℕ) (Ψ' : (θ : T) → F θ), (∀ θ, admissible θ Γ' (N θ) (Ψ' θ)) →
      (∀ θ, admissible θ Γ (k θ * N θ) (transfer Ψ' θ)) ∧
      ∀ a x, column Ψ' a x = line (twist x) * (κ / c (twist x) * row (transfer Ψ') a x)) :
    TransfersGridPeriods admissible period twist Γ' Γ k (c / line) transfer := by
  intro N Ψ' hΨ'
  obtain ⟨h_admissible, h_compare⟩ := h_turn N Ψ' hΨ'
  refine ⟨h_admissible, fun Ξ hΞ ↦ h_column _ _ fun a ↦ ?_⟩
  obtain ⟨β, hβ⟩ := h_row _ _ hΞ a
  refine ⟨κ * β, fun x ↦ ?_⟩
  rw [h_compare, hβ]
  simp [Units.val_div_eq_div_val, field]

open Fintype Function Matrix Space Submodule in
/-- The row seesaw sends a proportional family of periods on the diagonal
to a row period on the same line. The character on the larger space factors by the
splitting character of the line. -/
lemma ThetaLift.rowPeriod_mem_span_of_diagonalLinePeriod
    {E I I' J J' B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {s : I → ℤˣ} {s' : I' → ℤˣ} {t : J → ℤˣ} {t' : J' → ℤˣ}
    (V : Space E I s) (V' : Space E I' s') (S : Space E J t) (S' : Space E J' t')
    (line : Unit → ℤˣ)
    (e : I ≃ I') (he : s ∘ e.symm = s') (hV' : V' = V.reindex e he)
    (f : J ⊕ Unit ≃ J') (hf : Sum.elim t line ∘ f.symm = t')
    (hS' : S' = (S.sum (signedSpace E line)).reindex f hf)
    (a : B → ∀ (n : Type) [Fintype n], AutChar E)
    (h_char : ∀ o, a o J' = a o J * WeilData.upsilonU1)
    (h_reindexChar : ∀ o, a o I' = a o I)
    (M : B → Modulus E) (q : B → Gf E Unit)
    {X : B → Type} (W : ∀ o, Finset (X o)) (u : ∀ o, X o → ℂ) (c : B → ℂ)
    (matrix : ∀ o, X o → Matrix J' I' (M o).ResidueRing)
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ}
    {l : Bool → GInf E t → ℂ} {l' : Bool → GInf E t' → ℂ}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × J' × I') ℂ}
    {Φ' : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ}
    (y : ∀ o, X o → V'.Form (k' true)) (z : ∀ o, X o → S.Form (l true))
    (r : GInf E s) (p : MvPolynomial (NumberField.InfinitePlace E × Unit × I) ℂ) :
    ∀ (h_edge : IsEdgeFamily a k' l' true Φ) (h_edge' : IsEdgeFamily a k l false Φ'),
      (∀ g : GInf E t', ∃ β : ℂ, ∀ o,
        ∑ i ∈ W o, u o i *
          diagonalLinePeriod h_edge'.isConjKernelPair_target line f hf hS' (q o) g (z o i)
            (modLift V' S' (a o) Φ (Pi.single (matrix o i) 1) (k' true) (l' true) (y o i)) =
          β * c o) →
      (fun o ↦ ∑ i ∈ W o, u o i *
        periodPairing h_edge.isConjKernelPair_source
          (Weil.modKernelWeightAtRight V V' (signedSpace E line) e he hV'
            (a o I) WeilData.upsilonU1 (M o) (1, q o)
            ((matrix o i).submatrix f e).toRows₂ p)
          r (y o i)
          (modTransposedLift V S (a o) Φ' (Pi.single ((matrix o i).submatrix f e).toRows₁ 1)
            (l true) (k true) (z o i))) ∈ ℂ ∙ c := by
  intro h_edge h_edge' h_path
  have h_cont (o : B) : Continuous (fun x : G E t ↦ G.reindex f hf (G.sum (x, 1, q o))) :=
    (G.continuous_reindex f hf).comp
      (G.isClosedEmbedding_sum.continuous.comp (continuous_id.prodMk continuous_const))
  refine mem_span_singleton.2 ?_
  refine (seesaw_periods B (T := S') (W := W) (u := u) h_edge h_edge' fun A _ ↦ subset_span ?_).imp
    fun _ hβ ↦ funext fun o ↦ (hβ o).symm
  refine ⟨renameRowsCols f e (renameRowsCols .inl id A * renameRowsCols .inr id p),
    fun o i ↦ Pi.single (matrix o i) 1,
    fun o _ ↦ {
      weightFn := 1
      comparisonMap := ⟨fun x ↦ G.reindex f hf (G.sum (x, 1, q o)), h_cont o⟩
      isModerate := ⟨1, 0, by simp⟩
      height_le := ⟨_, fun _ ↦ hS' ▸ (height_reindex ..).trans_le (height_sum_le ..)⟩ },
    h_path, fun o i g h ↦ Eq.trans ?_ (one_mul _).symm⟩
  simp only [h_char o, h_reindexChar o]
  exact Weil.modKernelWeightAtRight_mul_of_sum V V' S S' (signedSpace E line) e he hV' f hf hS'
    (a o I) (a o J) WeilData.upsilonU1 (M o) (matrix o i) A p g h (1, q o)

open Fintype Function Matrix Space Submodule in
/-- The column seesaw sends proportional column periods to proportional
diagonal periods. The block products span the polynomials on the enlarged edge. -/
lemma ThetaLift.diagonalLinePeriod_proportional_of_columnPeriod
    {E I I' J J' B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {s : I → ℤˣ} {s' : I' → ℤˣ} {t : J → ℤˣ} {t' : J' → ℤˣ}
    (S : Space E I s) (S' : Space E I' s') (V : Space E J t) (V' : Space E J' t')
    (line : Unit → ℤˣ)
    (e : I ⊕ Unit ≃ I') (he : Sum.elim s line ∘ e.symm = s')
    (hS' : S' = (S.sum (signedSpace E line)).reindex e he)
    (f : J ≃ J') (hf : t ∘ f.symm = t') (hV' : V' = V.reindex f hf)
    (a : B → ∀ (n : Type) [Fintype n], AutChar E)
    (h_char : ∀ o, a o I' = a o I)
    (h_reindexChar : ∀ o, a o J' = a o J)
    (M : B → Modulus E) (q : B → Gf E Unit)
    {X : B → Type} (W : ∀ o, Finset (X o)) (u : ∀ o, X o → ℂ) (c : B → ℂ)
    (matrix : ∀ o, X o → Matrix J' I' (M o).ResidueRing)
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ}
    {l : Bool → GInf E t → ℂ} {l' : Bool → GInf E t' → ℂ}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ}
    {Φ' : MvPolynomial (NumberField.InfinitePlace E × J' × I') ℂ}
    (y : ∀ o, X o → S.Form (k true)) (z : ∀ o, X o → V'.Form (l' true)) :
    ∀ (h_edge : IsEdgeFamily a k l true Φ) (h_edge' : IsEdgeFamily a k' l' false Φ'),
      (∀ (r : GInf E t) (p : MvPolynomial (NumberField.InfinitePlace E × J × Unit) ℂ), ∃ β : ℂ, ∀ o,
        ∑ i ∈ W o, u o i *
          periodPairing h_edge'.isConjKernelPair_target
            (Weil.modKernelWeightAtLeft V V' (signedSpace E line) f hf hV'
              1 (a o J) (M o) (1, q o) ((matrix o i).submatrix f e).toCols₂ p)
            r (z o i)
            (modLift S V (a o) Φ (Pi.single ((matrix o i).submatrix f e).toCols₁ 1)
              (k true) (l true) (y o i)) =
          β * c o) →
      ∀ g : GInf E s', ∃ β : ℂ, ∀ o,
        ∑ i ∈ W o, u o i *
          diagonalLinePeriod h_edge.isConjKernelPair_source line e he hS' (q o) g (y o i)
            (modTransposedLift S' V' (a o) Φ' (Pi.single (matrix o i) 1)
              (l' true) (k' true) (z o i)) =
          β * c o := by
  intro h_edge h_edge' h_column g
  have h_cont (o : B) : Continuous (fun x : G E s ↦ G.reindex e he (G.sum (x, 1, q o))) :=
    (G.continuous_reindex e he).comp
      (G.isClosedEmbedding_sum.continuous.comp (continuous_id.prodMk continuous_const))
  let N (o : B) (_ : X o) : S.ModerateWeight S' := {
    weightFn := 1
    comparisonMap := ⟨fun x ↦ G.reindex e he (G.sum (x, 1, q o)), h_cont o⟩
    isModerate := ⟨1, 0, by simp⟩
    height_le := ⟨_, fun _ ↦ hS' ▸ (height_reindex ..).trans_le (height_sum_le ..)⟩ }
  have h_period := seesaw_periods B (S := S) (S' := V') (T := V) (T' := S')
    (c := c) (d := true) (d' := false) (𝔪 := M) (W := W) (u := u) (r := g)
    (y := y) (f := z) (Ψ' := fun o i ↦ Pi.single (matrix o i) 1) (N := N)
    h_edge h_edge' (MatrixAlgebra.top_le_of_column_products e f _ fun A C ↦ by
      refine subset_span ⟨A, fun o i ↦ Pi.single ((matrix o i).submatrix f e).toCols₁ 1,
        fun o i ↦ Weil.modKernelWeightAtLeft V V' (signedSpace E line) f hf hV'
          1 (a o J) (M o) (1, q o) ((matrix o i).submatrix f e).toCols₂ C,
        fun r ↦ h_column r C, fun o i h h' ↦ (one_mul _).trans ?_⟩
      simp only [h_char o, h_reindexChar o]
      have h_factor := Weil.modKernelWeightAtLeft_mul_of_sum S S' V V' (signedSpace E line)
        e he hS' f hf hV' (a o I) 1 (a o J) (M o) (matrix o i) A C h (1, q o) h'
      rw [mul_one] at h_factor
      exact h_factor)
  exact h_period


end
