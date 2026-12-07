module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Grid.EdgeCharacters
public import AutomorphicTheory.ThetaLift.Grid.GridEdgeData
public import AutomorphicTheory.ThetaLift.PathPeriods.GridFormMaps
public import AutomorphicTheory.ThetaLift.Grid.GridSpaces
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters
public import Representations.DiscreteSeries.YoungDiagram.General.GridMatching
public import KeyTheorems.Exchange.Squares.SquareLaw
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import Foundations.LinearAlgebra.General.LinearAlgebra.MatrixChains
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import Representations.SchurModule.YoungDiagram.General.TowerWeights

/-!
# Grid characters, node spaces, lift maps, and periods

The constructions take the characters, level, indexed spaces, and edge lifts for two grids.
They describe the maps along a path and the pairing at the diagonal against the path data.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open Exchange

open Exchange

open Rows

open Exchange

noncomputable section

namespace ThetaLift

open WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}

/-- `gridLiftChar χ₀ χ gap ϑ vertical j rank =
liftChar χ₀ χ gap (bif vertical then ϑ.pow (j + 1) else TameChar.one) (j + 1) *
upsilonU1 ^ ((rank + (!vertical).toNat) / 2)` gives the character of a grid edge.
For the grid parameters, `gap = 2 * halfGap`. -/
def gridLiftChar (base levelChar : AutChar E) (gap : ℕ) (ϑ : TameChar E level)
    (vertical : Bool) (j rank : ℕ) : AutChar E :=
  liftChar base levelChar gap (bif vertical then ϑ.pow (j + 1) else TameChar.one) (j + 1) *
    upsilonU1 ^ ((rank + (!vertical).toNat) / 2)

/-- The weight and residue characters of the grid edge lift. The splitting
character shifts the weight and is trivial on the residue fields. -/
lemma gridLiftChar_hasWeight {base levelChar : AutChar E}
    {weight : NumberField.InfinitePlace E → ℕ}
    {localChar : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_base : base.HasWeight (fun τ ↦ -(weight τ : ℤ)) 1)
    (h_level : levelChar.HasWeight 0 localChar)
    (gap : ℕ) (ϑ : TameChar E level) (vertical : Bool) (j rank : ℕ) :
    (gridLiftChar base levelChar gap ϑ vertical j rank).HasWeight
      (fun τ ↦ DiscreteSeries.gridWeightAt vertical rank (weight τ + (j + 1) * gap))
      (gridLiftTamePart localChar ϑ.tamePart vertical j) := by
  let ξ : TameChar E level := bif vertical then ϑ.pow (j + 1) else TameChar.one
  have h := (liftChar_hasWeight h_base h_level gap ξ (j + 1)).mul_upsilonU1_pow
    ((rank + (!vertical).toNat) / 2)
  cases vertical <;> exact h


/-- The common weights of the grid lift characters turn a correspondence of
the two real parameters into an edge family. The same construction applies to
either direction. -/
lemma gridLiftChar_isEdgeFamily
    {E I n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype n'] [DecidableEq n'] [Nonempty n'] {level : ℕ}
    {base levelChar : AutChar E} {w₀ w : NumberField.InfinitePlace E → ℕ}
    {localChar : (v : FinPlace E) → MulChar (ResField v) ℂ}
    (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    (h_level : levelChar.HasWeight 0 localChar)
    (gap : ℕ) (ϑ : I → TameChar E level) (c d : Bool) (j : ℕ)
    (h_weight : ∀ τ, w τ = w₀ τ + (j + 1) * gap)
    {s : n → ℤˣ} {s' : n' → ℤˣ}
    {l : NumberField.InfinitePlace E → n → ℤ} {l' : NumberField.InfinitePlace E → n' → ℤ}
    (h_corr : ParamsCorrespond
      (fun τ ↦ gridWeightAt c (Fintype.card n) (w τ))
      (fun τ ↦ gridWeightAt c (Fintype.card n') (w τ))
      (negIf d l) (negIf d l') s s') :
    IsEdgeFamily
      (fun x (N : Type) [Fintype N] ↦ gridLiftChar base levelChar gap (ϑ x) c j (Fintype.card N))
      (kernelPair l s) (kernelPair l' s') d
      (jointHarmonic
        (fun τ ↦ gridWeightAt c (Fintype.card n) (w τ))
        (fun τ ↦ gridWeightAt c (Fintype.card n') (w τ))
        (negIf d l) (negIf d l') s s') := by
  refine isEdgeFamily_of_paramsCorrespond _ d
    (ψ := fun x ↦ gridLiftTamePart localChar (ϑ x).tamePart c j) ?_ ?_ h_corr
  · intro x
    simpa only [h_weight] using gridLiftChar_hasWeight h_base h_level gap (ϑ x) c j (Fintype.card n)
  · intro x
    simpa only [h_weight] using gridLiftChar_hasWeight h_base h_level gap (ϑ x) c j (Fintype.card n')

end ThetaLift

namespace DiscreteSeries

/-- Match the two adjacent subdiagonal grid nodes in increasing order within
each sign. Their cardinalities and the counts of negative signs agree. -/
def orderedGridSubdiagonalMatching {I : Type} [Fintype I] {r : ℕ}
    (number : I ≃ Fin r) (k t m : ℕ) (h_rank : r + 1 = k + m) (ht : Odd t) (j : ℕ) :
    GridNodeIndex I t true j (j + 1) ≃ GridNodeIndex I t false (j + 1) j :=
  orderedSignMatching (gridIndexNumberAt number t true j (j + 1))
    (gridIndexNumberAt number t false (j + 1) j)
    (card_gridNodeIndex_subdiagonal (I := I) ht j)
    (negCount_gridSignsAt_subdiagonal number k t m h_rank j)

/-- The subdiagonal matching preserves the signs at the two grid nodes. -/
lemma orderedGridSubdiagonalMatching_spec {I : Type} [Fintype I] {r : ℕ}
    (number : I ≃ Fin r) (k t m : ℕ) (h_rank : r + 1 = k + m) (ht : Odd t) (j : ℕ) :
    gridSignsAt number k t 0 false (j + 1) j ∘
        orderedGridSubdiagonalMatching number k t m h_rank ht j =
      gridSignsAt number k t 0 true j (j + 1) :=
  orderedSignMatching_spec (gridIndexNumberAt number t true j (j + 1))
    (gridIndexNumberAt number t false (j + 1) j)
    (card_gridNodeIndex_subdiagonal (I := I) ht j)
    (negCount_gridSignsAt_subdiagonal number k t m h_rank j)

end DiscreteSeries

namespace ThetaLift

open AutomorphicForm.LevelPlaces Ideal

/-- `(S.levelModulus depth).ideal ≤ (triangle z).ideal` for either triangle.
At the lower grid the chosen-place exponent decreases to one. At the upper grid the twist
places are omitted. -/
lemma gridModulusIdeal_le_triangleIdeal {E : Type} [Field E] [CMType E]
    (S : LevelPlaces E) {depth : ℕ} (h_depth : 1 ≤ depth)
    (triangle : Bool → Modulus E)
    (h_lower : (triangle false).ideal = (S.levelModulus 1).ideal)
    (h_upper : (triangle true).ideal = (S.levelModulus depth false).ideal)
    (z : Bool) : (S.levelModulus depth).ideal ≤ (triangle z).ideal := by
  cases z
  · rw [h_lower]
    simp only [levelModulus, ite_true]
    exact mul_mono_left (pow_le_pow_right h_depth)
  · rw [h_upper]
    simp only [levelModulus, ite_true, Bool.false_eq_true, ite_false, mul_one]
    exact Ideal.mul_le_left

end ThetaLift

namespace ThetaLift

open Matrix Space

section NodeSpaces

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {ι : Bool → ℕ → ℕ → Type} [∀ z i j, Fintype (ι z i j)]
  [∀ z i j, DecidableEq (ι z i j)]
  (ε : (z : Bool) → ℕ → (i j : ℕ) → ι z i j → ℤˣ)
  (lowerColumn : ∀ j, Space E (ι false 0 j) (ε false 0 0 j))
  (h_origin : ∀ z o, -(ε z o 0 0) = ε z (o + 1) 0 0)

/-- The subdiagonal nodes on each grid have the same signed space after
reindexing by the given sign-preserving equivalence. -/
lemma gridNodeSpace_subdiagonal_eq_reindex
    (upperOrigin : Space E (ι true 0 0) (ε true 0 0 0)) (j : ℕ)
    (e : ι true j (j + 1) ≃ ι false (j + 1) j)
    (h_signs : ε false 0 (j + 1) j ∘ e = ε true 0 j (j + 1)) :
    gridNodeSpace ε lowerColumn upperOrigin h_origin 0 true j (j + 1) =
      (gridNodeSpace ε lowerColumn upperOrigin h_origin 0 false (j + 1) j).reindex e.symm h_signs := by
  cases j <;> exact signedSpace_eq_reindex _ rfl

/-- At each diagonal node the upper space is the lower space plus the line of
the alternating sign, with coordinates relabelled by the given diagonal
matching. The construction supplies this relation at the origin. -/
lemma gridNodeSpace_diagonal_eq_sum {last : ℕ} (j : ℕ) (hj : j ≤ last)
    (e : ∀ i, ι false i i ⊕ Unit ≃ ι true i i)
    (h_signs : ∀ i ≤ last,
      (ε false 0 i i ⊕ᵥ (fun _ : Unit ↦ (-1) ^ i)) ∘ (e i).symm = ε true 0 i i) :
    let upperOrigin := ((lowerColumn 0).sum (signedSpace E (fun _ : Unit ↦ (-1) ^ (0 : ℕ)))).reindex
      (e 0) (h_signs 0 (Nat.zero_le _))
    gridNodeSpace ε lowerColumn upperOrigin h_origin 0 true j j =
      ((gridNodeSpace ε lowerColumn upperOrigin h_origin 0 false j j).sum
        (signedSpace E fun _ : Unit ↦ (-1) ^ j)).reindex (e j) (h_signs j hj) := by
  cases j
  · rfl
  · refine signedSpace_eq_reindex _ (Units.ext ((fromBlocks_diagonal ..).trans ?_))
    exact congrArg diagonal (funext fun x ↦ by rcases x with _ | _ <;> rfl)

end NodeSpaces

/-- `gapThreshold (GridNodeIndex I t z i j) 0 ≤ 2 * halfGap` ensures that the two
kernels of the grid node are cuspidal and conjugate. -/
lemma isConjKernelPair_kernelPair_gridParamAt
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {r k t halfGap i j : ℕ} {z : Bool}
    (number : I ≃ Fin r) (weight : NumberField.InfinitePlace E → ℕ)
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap)
    (h_r : Odd r) (h_t : Odd t)
    (h_weight : ∀ v, 2 * (2 * halfGap) ≤ liftWeightAt (weight v) halfGap 1)
    (h_gap : gapThreshold (GridNodeIndex I t z i j) 0 ≤ 2 * halfGap) :
    IsConjKernelPair (kernelPair
      (fun v ↦ gridParamAt number t 0 z i j (targetParameterAt k (weight v) halfGap)
        (liftWeightAt (weight v) halfGap))
      (gridSignsAt number k t 0 z i j)) := by
  let : Nonempty (GridNodeIndex I t z i j) :=
    nonempty_gridNodeIndex_of_nonempty ⟨number.symm ⟨0, h_r.pos⟩⟩ t z i j
  exact isConjKernelPair_kernelPair (d := false) fun v ↦
    (hasGap_gridParamAt number h_k h_sizes h_r h_t (h_weight v)).mono h_gap

/-- With no twist places, the grid level ideal is generated by the corresponding
power of the squarefree generator of the chosen places. -/
lemma ideal_gridLevel_eq_span_pow_of_isEmpty
    {E : Type} [Field E] [CMType E] (S : LevelPlaces E) [IsEmpty S.TwistIndex]
    {π : NumberField.RingOfIntegers E} (hπ : π ≠ 0)
    (h_range : Set.range S.chosenPlace = {w : FinPlace E | π ∈ w.asIdeal})
    (h_val : ∀ {w : FinPlace E}, π ∈ w.asIdeal → w.intValuation π = WithZero.exp (-1))
    (c : ℕ) :
    (S.levelModulus c).ideal = Ideal.span {π ^ c} := by
  have h_prod := NumberFields.span_singleton_eq_prod_asIdeal S.chosenPlace hπ h_range
    (S.apart.injective.comp Sum.inl_injective) h_val
  have h_twist : (∏ i : S.TwistIndex, (S.twistPlace i).asIdeal) = 1 :=
    Finset.prod_eq_one fun i _ ↦ isEmptyElim i
  calc
    (S.levelModulus c).ideal = (∏ i : S.ChosenIndex, (S.chosenPlace i).asIdeal) ^ c := by
      simp [LevelPlaces.levelModulus, h_twist]
    _ = Ideal.span {π ^ c} := by rw [← h_prod, Ideal.span_singleton_pow]

end ThetaLift

namespace ThetaLift

/-- `HasGridTameCharacters M direction stage source target …` gives both characters at
each edge the prescribed weight and tame part `gridLiftTamePart base twist (direction i) (stage i)`. -/
structure HasGridTameCharacters {E ι : Type} [Field E] [CMType E] (M : Modulus E)
    (direction : ι → Bool) (stage : ι → ℕ) (source target : ι → AutChar E)
    (base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    (chosen Q : Set (FinPlace E))
    (sourceWeight targetWeight : ι → NumberField.InfinitePlace E → ℤ) : Prop where
  /-- The modulus covers the chosen places and the twist places of vertical edges. -/
  places_subset : ∀ i, chosen ∪ (if direction i then Q else ∅) ⊆ M.places
  /-- The base character is trivial away from the chosen places. -/
  base_eq_one : ∀ w ∉ chosen, base w = 1
  /-- The twist character is trivial away from its support. -/
  twist_eq_one : ∀ w ∉ Q, twist w = 1
  /-- The source character has the prescribed weight and tame part. -/
  source_hasWeight : ∀ i, (source i).HasWeight (sourceWeight i)
    (gridLiftTamePart base twist (direction i) (stage i))
  /-- The target character has the prescribed weight and tame part. -/
  target_hasWeight : ∀ i, (target i).HasWeight (targetWeight i)
    (gridLiftTamePart base twist (direction i) (stage i))

/-- When the modulus contains the two supports, an edge character evaluated on an integral point
is the residue character evaluated on the reduced determinant. -/
lemma gridLiftChar_apply_det {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (M : Modulus E) {chosen Q : Set (FinPlace E)} (h_places : chosen ∪ Q ⊆ M.places)
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {χ : AutChar E} {weight : NumberField.InfinitePlace E → ℤ} {c : Bool} {j : ℕ}
    (h_weight : χ.HasWeight weight (gridLiftTamePart base twist c j))
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ w ∉ Q, twist w = 1)
    (s : n → ℤˣ) (k : stdLevel E n) :
    χ.val (G.det (s := s) (1, k.val)) =
      M.charOfTamePart (gridLiftTamePart base twist c j) (M.reductionGL k).val.det := by
  refine h_weight.apply_det_eq_charOfTamePart (fun w hw ↦ ?_) k
  have hw_chosen : w ∉ chosen := fun h ↦ hw (h_places (Or.inl h))
  have hw_twist : w ∉ Q := fun h ↦ hw (h_places (Or.inr h))
  cases c <;> simp [gridLiftTamePart, h_base w hw_chosen, h_twist w hw_twist]

end ThetaLift

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

namespace ThetaLift

open Fintype

/-- The index of the residue level at a node, viewed as a complex coefficient. -/
abbrev gridNodeResidueLevelIndex {R A : Type*} [CommRing R] [CommRing A]
    {ι : GridNode → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (reduce : R →+* A) (p : GridNode) : ℂ :=
  (gridNodeResidueLevel (ι := ι) reduce p).index

/-- A bound on the number of matrices over a finite coefficient ring when both ranks are at most
`rank`. -/
abbrev edgeMatrixCountBound (R : Type*) [Fintype R] (rank : ℕ) : ℕ := card R ^ rank ^ 2

/-- A bound on the number of column vectors over a finite coefficient ring for ranks at most
`rank`. -/
abbrev vectorCountBound (R : Type*) [Fintype R] (rank : ℕ) : ℕ := card R ^ rank

/-- The row and column rank bounds yield the uniform matrix-count bound. -/
lemma card_matrix_le_edgeMatrixCountBound {R I J : Type*} [Fintype R] [Nonempty R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {rank : ℕ}
    (h_rows : card I ≤ rank) (h_cols : card J ≤ rank) :
    card (Matrix I J R) ≤ edgeMatrixCountBound R rank := by
  rw [card_congr Matrix.of.symm, card_fun, card_fun, ← pow_mul, edgeMatrixCountBound, sq]
  exact Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul h_cols h_rows)

/-- The rank bound yields the uniform column-count bound. -/
lemma card_column_le_vectorCountBound {R I : Type*} [Fintype R] [Nonempty R]
    [Fintype I] [DecidableEq I] {rank : ℕ} (h_rank : card I ≤ rank) :
    card (Matrix I Unit R) ≤ vectorCountBound R rank :=
  (card_congr Matrix.of.symm).trans_le <| by
    simpa [vectorCountBound] using Nat.pow_le_pow_right Fintype.card_pos h_rank

end ThetaLift

namespace ThetaLift.GridPath

variable {E : Type} [Field E] [CMType E] {R : Type*} {ι : GridNode → Type}
    [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] {a₀ b₀ a b : ℕ}
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}

/-- `p.formMap S z V κ down right = liftₖ ∘ ⋯ ∘ lift₁` composes the lifts along
the successive edges of `p`, with the matrix from `S` on each edge. -/
def formMap (p : GridPath a₀ b₀ a b) (S : GridEdgeTuple R ι) (z : Bool)
    (V : ∀ i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ i j, GInf E (sign z i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V i (j + 1)).Form (κ i (j + 1)) →ₗ[ℂ] (V i j).Form (κ i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V i j).Form (κ i j) →ₗ[ℂ] (V (i + 1) j).Form (κ (i + 1) j)) :
    (V a₀ b₀).Form (κ a₀ b₀) →ₗ[ℂ] (V a b).Form (κ a b) :=
  gridPathFormMap V κ (fun i j ↦ down i j (S (columnEdge z i j)))
    (fun i j ↦ right i j (S (rowEdge z i j))) p

/-- A column path composes the descending chain evaluated at the matrices on its edges. -/
lemma column_formMap_eq_descendingChainWithMatrices [CommRing R] {m b : ℕ}
    (hb : b ≤ m) (S : GridEdgeTuple R ι) (z : Bool)
    {s : ∀ i j, ι (z, i, j) → ℤˣ}
    (V : ∀ i j, Space E (ι (z, i, j)) (s i j))
    (κ : ∀ i j, GInf E (s i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V i (j + 1)).Form (κ i (j + 1)) →ₗ[ℂ] (V i j).Form (κ i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V i j).Form (κ i j) →ₗ[ℂ] (V (i + 1) j).Form (κ (i + 1) j)) :
    gridPathFormMap V κ (fun i j ↦ down i j (S (columnEdge z i j)))
      (fun i j ↦ right i j (S (rowEdge z i j))) (GridPath.column hb) =
      LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (z, 0, i))
        (F := fun i ↦ (V 0 i).Form (κ 0 i)) (fun i ↦ down 0 i)
        (fun i : ↥(Finset.Ico b m) ↦ S (columnEdge z 0 i.val)) := by
  induction hb using Nat.decreasingInduction with
  | self =>
    simp [GridPath.column_self, gridPathFormMap, LinearMap.descendingChainWithMatrices,
      LinearMap.descendingChain_self]
  | of_succ i hi ih =>
    rw [LinearMap.descendingChainWithMatrices_cons hi, GridPath.column_of_lt hi]
    simp only [gridPathFormMap, ih]

/-- Only the matrices on the edges traversed by the path affect the resulting map of forms. -/
lemma formMap_congr (p : GridPath a₀ b₀ a b) {S S' : GridEdgeTuple R ι} (z : Bool)
    (V : ∀ i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ i j, GInf E (sign z i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V i (j + 1)).Form (κ i (j + 1)) →ₗ[ℂ] (V i j).Form (κ i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V i j).Form (κ i j) →ₗ[ℂ] (V (i + 1) j).Form (κ (i + 1) j))
    (h_edges : ∀ e ∈ p.edges z, S e = S' e) :
    p.formMap S z V κ down right = p.formMap S' z V κ down right :=
  gridPathFormMap_congr (z := z) V κ
    (fun i j ↦ down i j (S (columnEdge z i j)))
    (fun i j ↦ right i j (S (rowEdge z i j)))
    (downMap' := fun i j ↦ down i j (S' (columnEdge z i j)))
    (rightMap' := fun i j ↦ right i j (S' (rowEdge z i j))) p
    (fun i j he ↦ congrArg (down i j) (h_edges _ he))
    (fun i j he ↦ congrArg (right i j) (h_edges _ he))

end ThetaLift.GridPath

section

open Space

namespace ThetaLift

open Space

section LinePeriod

variable {E n n' : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} {S : Space E n s} {T : Space E n' t}
  {k : Bool → GInf E s → ℂ} {d : Bool} {k' : GInf E t → ℂ}

/-- `diagonalLinePeriod … q g y φ = ∫ x, y x * φ (G.reindex e h_sign (G.sum (x, 1, q)) * (g, 1))`
over the quotient of the smaller group. The height estimate comes from the orthogonal sum
and its reindexing. -/
def diagonalLinePeriod (hK : IsConjKernelPair k) (line : Unit → ℤˣ)
    (e : n ⊕ Unit ≃ n') (h_sign : Sum.elim s line ∘ e.symm = t)
    (h_sum : T = (S.sum (signedSpace E line)).reindex e h_sign)
    (q : Gf E Unit) (g : GInf E t) :
    S.Form (k d) →ₗ[ℂ] T.Form k' →ₗ[ℂ] ℂ :=
  periodPairing hK
    { weightFn := 1
      comparisonMap := ⟨fun x ↦ G.reindex e h_sign (G.sum (x, 1, q)), by fun_prop⟩
      isModerate := ⟨1, 0, by simp⟩
      height_le := ⟨_, fun _ ↦ h_sum ▸ (height_reindex ..).trans_le (height_sum_le ..)⟩ }
    g

open MeasureTheory in
/-- The diagonal line period evaluates as the unweighted integral after
moving along the included space and translating at the prescribed points. -/
lemma diagonalLinePeriod_apply (hK : IsConjKernelPair k) (line : Unit → ℤˣ)
    (e : n ⊕ Unit ≃ n') (h_sign : Sum.elim s line ∘ e.symm = t)
    (h_sum : T = (S.sum (signedSpace E line)).reindex e h_sign)
    (q : Gf E Unit) (g : GInf E t) (f : S.Form (k d)) (φ : T.Form k') :
    diagonalLinePeriod hK line e h_sign h_sum q g f φ =
      ∫ x : G E s, f.val x * φ.val (G.reindex e h_sign (G.sum (x, 1, q)) * (g, 1))
        ∂S.quotMeasure := by
  simp [diagonalLinePeriod, periodPairing]

end LinePeriod

/-- The grid period is the weighted sum of the pairings of the two transported forms. -/
def TwoGridPath.periodSum {m : ℕ} (Γ : TwoGridPath m)
    {R : Type*} [Zero R] [Fintype R] {ι : GridNode → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] [Module ℂ A] [Module ℂ B]
    (Ψ : GridEdgeTuple R ι → ℂ) (pairing : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    (left : GridEdgeTuple R ι → A) (right : GridEdgeTuple R ι → B) : ℂ :=
  ∑ S ∈ gridTuplesOn R ι Γ.edges, Ψ S * pairing (left S) (right S)

end ThetaLift

end

end
