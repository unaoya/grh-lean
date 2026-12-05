module

public import New.YoungDiagram.Grids.CornerCounts
public import AutomorphicTheory.Weil.DualPair.Flip
public import AutomorphicTheory.ThetaLift.Grid.Paths
public import AutomorphicTheory.ThetaLift.Grid.GridSpaces
public import AutomorphicTheory.ThetaLift.Grid.GridFormMaps
public import AutomorphicTheory.ThetaLift.Grid.GridEdgeData
public import AutomorphicTheory.ThetaLift.Grid.SupportedGridTuples
public import AutomorphicTheory.ThetaLift.Grid.PathData
public import AutomorphicTheory.ThetaLift.Grid.EdgeCharacters
public import AutomorphicTheory.ThetaLift.Grid.GridPeriodTransfer
public import KeyTheorems.Exchange.Squares.SquareLaw
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant
public import New.LowerBound.ComparisonGeometry.ComparisonData
public import New.AutomorphicForm.Levels.ExchangeModuli
public import New.YoungDiagram.Indices.LabelsAndIndexTypes
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.LowerRow.RowLiftData
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.ThetaLift.UpperRow.ColumnLiftData
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal

/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = New.Data.piM`, of norm `M`, generates the product of the chosen
places, and Q is the product of the places of `ϑ`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Main definitions and results

* `New.Data.gridModulus`: the modulus `𝔪 = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`New.Data.gridModulus_one_ideal`).
* `New.Data.liftMove`, `New.Data.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `ThetaLift.IsGridPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `New.Data.gridPeriod`, `ThetaLift.GridPeriodProportionalTo`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `NumberFields.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `ThetaLift.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace LinearMap

variable {F : ℕ → Type*} [∀ j, AddCommMonoid (F j)] [∀ j, Module ℂ (F j)]
    {m j : ℕ}

/-- Compose the successive maps from stage `m` down to stage `j`. At stage `m` this is the
identity, and above stage `m` it is zero. -/
def descendingChain (step : ∀ i, F (i + 1) →ₗ[ℂ] F i) (m j : ℕ) :
    F m →ₗ[ℂ] F j :=
  if j < m then
    (step j).comp (descendingChain step m (j + 1))
  else if h : m = j then
    h ▸ (LinearMap.id : F m →ₗ[ℂ] F m)
  else
    0

/-- Below the top of the chain, the composite first descends to the next stage. -/
lemma descendingChain_of_lt (step : ∀ i, F (i + 1) →ₗ[ℂ] F i) (hj : j < m) :
    descendingChain step m j = (step j).comp (descendingChain step m (j + 1)) := by
  rw [descendingChain, ite_eq_left hj]

/-- At the top stage no maps have been applied. -/
lemma descendingChain_self (step : ∀ i, F (i + 1) →ₗ[ℂ] F i) (m : ℕ) :
    descendingChain step m m = LinearMap.id := by
  rw [descendingChain, ite_eq_right (lt_irrefl _), dite_eq_left rfl]

end LinearMap

namespace ThetaLift

open WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}

/-- The grid edge uses the next lift character, with the stage power of the
twist on vertical edges. The splitting-character exponent uses the rank of the
node and rounds according to the direction. Formerly `New.Data.gridChar`. -/
def gridLiftChar (base levelChar : AutChar E) (gap : ℕ) (ϑ : TameChar E level)
    (vertical : Bool) (j rank : ℕ) : AutChar E :=
  liftChar base levelChar gap (bif vertical then ϑ.pow (j + 1) else TameChar.one) (j + 1) *
    upsilonU1 ^ ((rank + (!vertical).toNat) / 2)

/-- The weight and residue characters of the grid edge lift. The splitting
character shifts the weight and is trivial on the residue fields. Formerly
`New.Data.gridChar_hasWeight`. -/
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
either direction. Formerly the character-family construction in
`New.Data.isEdgeFamily_grid_succ_left` and `New.Data.isEdgeFamily_grid_succ_right`. -/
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
each sign. Their cardinalities and the counts of negative signs agree.
Formerly `New.Data.orderedSubdiagonalMatching`. -/
def orderedGridSubdiagonalMatching {I : Type} [Fintype I] {r : ℕ}
    (number : I ≃ Fin r) (k t m : ℕ) (h_rank : r + 1 = k + m) (ht : Odd t) (j : ℕ) :
    GridNodeIndex I t true j (j + 1) ≃ GridNodeIndex I t false (j + 1) j :=
  orderedSignMatching (gridIndexNumberAt number t true j (j + 1))
    (gridIndexNumberAt number t false (j + 1) j)
    (card_gridNodeIndex_subdiagonal (I := I) ht j)
    (negCount_gridSignsAt_subdiagonal number k t m h_rank j)

/-- The subdiagonal matching preserves the signs at the two grid nodes.
Formerly `New.Data.orderedSubdiagonalMatching_spec`. -/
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

/-- The full grid modulus lies in both triangle ideals. At the lower grid
the chosen-place exponent decreases to one. At the upper grid the twist
places are omitted. Formerly `New.Data.gridModulus_ideal_le_triangleModulus_ideal`. -/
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
reindexing by the given sign-preserving equivalence.
Formerly `New.Data.gridSpace_subdiagEquiv`. -/
lemma gridNodeSpace_subdiagonal_eq_reindex
    (upperOrigin : Space E (ι true 0 0) (ε true 0 0 0)) (j : ℕ)
    (e : ι true j (j + 1) ≃ ι false (j + 1) j)
    (h_signs : ε false 0 (j + 1) j ∘ e = ε true 0 j (j + 1)) :
    gridNodeSpace ε lowerColumn upperOrigin h_origin 0 true j (j + 1) =
      (gridNodeSpace ε lowerColumn upperOrigin h_origin 0 false (j + 1) j).reindex e.symm h_signs := by
  cases j <;> exact signedSpace_eq_reindex _ rfl

/-- At each diagonal node the upper space is the lower space plus the line of
the alternating sign, with coordinates relabelled by the given diagonal
matching. The construction supplies this relation at the origin.
Formerly `New.Data.gridSpace_diag`. -/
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

/-- The grid node has a pair of conjugate cuspidal kernels once the parameter
gap dominates the threshold for the column rank. -/
lemma isConjKernelPair_kernelPair_gridParamAt
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {r k t m halfGap i j : ℕ} {z : Bool}
    (number : I ≃ Fin r) (weight : NumberField.InfinitePlace E → ℕ)
    (h_rank : r + 1 = k + m) (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap)
    (h_r : Odd r) (h_t : Odd t) (hi : i ≤ m) (hj : j ≤ m)
    (h_weight : ∀ v, 2 * (2 * halfGap) ≤ liftWeightAt (weight v) halfGap 1)
    (h_gap : 500 * (2 * columnStageRank k t m) ^ 3 ≤ 2 * halfGap) :
    IsConjKernelPair (kernelPair
      (fun v ↦ gridParamAt number t 0 z i j (targetParameterAt k (weight v) halfGap)
        (liftWeightAt (weight v) halfGap))
      (gridSignsAt number k t 0 z i j)) := by
  have h_base : Fintype.card I = r := by
    simpa only [Fintype.card_fin] using Fintype.card_congr number
  have h_card_eq : Fintype.card (GridNodeIndex I t z i j) =
      r + z.toNat + i * (t + z.toNat) + j * (t - z.toNat) := by
    rw [card_gridNodeIndex, h_base]
  let : Nonempty (GridNodeIndex I t z i j) := Fintype.card_pos_iff.mp (by
    rw [h_card_eq]
    have := h_r.pos
    omega)
  have h_card : Fintype.card (GridNodeIndex I t z i j) ≤ 2 * columnStageRank k t m := by
    calc
      _ = r + z.toNat + i * (t + z.toNat) + j * (t - z.toNat) := h_card_eq
      _ ≤ r + z.toNat + m * (t + z.toNat) + m * (t - z.toNat) := by gcongr
      _ ≤ _ := by
        have h_tm : m ≤ m * t := by simpa using Nat.mul_le_mul_left m h_t.pos
        cases z <;> simp [columnStageRank, Nat.mul_add, mul_tsub] <;> omega
  refine isConjKernelPair_kernelPair (d := false) fun v ↦
    (hasGap_gridParamAt number h_k h_sizes h_r h_t (h_weight v)).mono ?_
  simp only [gapThreshold, Nat.add_zero]
  calc
    _ ≤ 500 * (2 * columnStageRank k t m) ^ 3 := by gcongr
    _ ≤ _ := h_gap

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

namespace New.Data

/-!
## The moduli and levels of the grids

* `New.Data.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus by the two triangle ideal inclusions.
-/

section GridModuli

open Ideal Quotient

variable {P : Parameters} {D : Data P} (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m))

/-- `D.natB` is nonzero. -/
instance instNeZeroNatB : NeZero D.natB := .of_pos D.nat_le_of_hasLogBound

/-- The element `ϖ ^ D.natB` of the ring of integers of `E`, with `ϖ = D.piM` the generator of
the product of the chosen places. -/
def gridLevelGen : NumberField.RingOfIntegers D.E := D.piM ^ D.natB

/-- The nonzero generator defines a principal level. -/
instance gridLevelGen_fact_ne_zero : Fact (D.gridLevelGen ≠ 0) :=
  ⟨pow_ne_zero _ D.piM_ne_zero⟩

/-- The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power
`D.natB`, times the product of the places of `ϑ`. -/
abbrev gridModulus : Modulus D.E := D.twistModulus ϑ D.natB

lemma gridModulus_one_ideal : (D.gridModulus 1).ideal = span {D.gridLevelGen} := by
  let S := D.levelPlaces ClassField.TameChar.one
  let : IsEmpty S.TwistIndex := ⟨fun w ↦ by
    have hw : S.twistPlace w ∈ (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N)).Q := w.2
    simp at hw⟩
  exact ThetaLift.ideal_gridLevel_eq_span_pow_of_isEmpty S D.piM_ne_zero
    (FinPlace.range_ofAbovePrimeDividing D.piM_mul_star)
    (fun {_} hw ↦ CyclotomicTower.Parameters.intValuation_eq_exp_neg_one_of_mem D.levelPrime_modEq_one
      (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star D.levelPrime_prime D.levelPrime_injective) hw)
    D.natB

/-- The twist whose places divide `New.Data.triangleModulus`: `ϑ` in the grid `false`, the trivial
twist in the grid `true`. -/
abbrev triangleTwist (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : Bool → (ClassField.MFoldTwist D.E (D.M * D.N) D.m)
  | false => ϑ
  | true => 1

variable (D) in
/-- The exponent of the chosen places in `New.Data.triangleModulus`: `1` in the grid `false`,
`D.natB` in the grid `true`. -/
abbrev triangleExponent : Bool → ℕ
  | false => 1
  | true => D.natB

/-- The exponent `D.triangleExponent z` is nonzero in both grids. -/
instance instNeZeroTriangleExponent (z : Bool) : NeZero (D.triangleExponent z) := by
  cases z <;> infer_instance

/-- The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the
transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of
the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.natB` if `z` is true. Here `ϖ = D.piM`. -/
abbrev triangleModulus (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : Modulus D.E :=
  D.twistModulus (triangleTwist ϑ z) (D.triangleExponent z)

/-- Reduction from the residue ring of `New.Data.gridModulus` = ϖ^b Q to that of
`New.Data.triangleModulus`, which is ϖQ for z false and ϖ^b for z true, with b = `D.natB`. -/
abbrev reduceToTriangle (z : Bool) :
    NumberField.RingOfIntegers D.E ⧸ (gridModulus ϑ).ideal →+*
      NumberField.RingOfIntegers D.E ⧸ (triangleModulus z ϑ).ideal :=
  factor (ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ϑ.toTameChar)
    (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus z ϑ) rfl rfl z)

end GridModuli

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

section GridDefs

open Matrix Fintype Exchange Space

variable {P : Parameters} {D : Data P} (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) {z : Bool} {i j a b : ℕ} (c : Bool)
  (l : ℕ) (n : Type) [Fintype n]

/-! ### Spaces, types, characters and levels -/

/-- The hermitian spaces at the nodes `(z, i, j)` with offset `o`: the triangles are `i = 0` and the
grids `o = 0`. For `o = 0` they are `Y_j` along the first column of grid `Y` and `Y₀` plus a line
at the corner of grid `Ỹ`. At `i = j = 0` offset `o` multiplies the space by `(-1) ^ o`. All other
spaces are orthogonal sums of lines with the signs `gridSigns`. -/
def gridSpace : ∀ (o : ℕ) (z : Bool) (i j : ℕ), Space D.E (D.GridIndex z i j) (D.gridSigns z o i j) := by
  letI : ∀ z i j, Fintype (D.GridIndex z i j) := fun _ _ _ ↦ inferInstance
  letI : ∀ z i j, DecidableEq (D.GridIndex z i j) := fun _ _ _ ↦ inferInstance
  exact ThetaLift.gridNodeSpace (ι := D.GridIndex) D.gridSigns D.spaceY
    (((D.spaceY 0).sum (signedSpace D.E 1)).reindex (Equiv.refl (D.Y 0 ⊕ Unit))
      D.gridSigns_true_zero.symm) (fun _ _ ↦ rfl)

/-- The forms of the kernel at a node for the parameter `-gridParam`:
conjugate forms in grid `Y`, and forms in grid `Ỹ`, whose `gridParam` carries the opposite sign. -/
abbrev GridForm (z : Bool) (a b : ℕ) : Type :=
  (D.gridSpace 0 z a b).Form (kernelPair (D.gridParam z 0 a b) (D.gridSigns z 0 a b) true)

/-- The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. Write
`μ = D.untwistedLiftChar (l + 1)`, so that `D.liftChar ξ (l + 1) = μ ξ` for a tame character `ξ`,
and `υ = WeilData.upsilonU1` for the splitting character restricted to the norm-one ideles. For a
vertical edge (`c = true`) the character is `μ ϑ ^ (l + 1) υ ^ ⌊card n / 2⌋`. For a horizontal edge
(`c = false`) it is `μ υ ^ ⌈card n / 2⌉`, without twist. -/
def gridChar : AutChar D.E :=
  D.liftChar (bif c then ϑ.pow (l + 1) else ClassField.TameChar.one) (l + 1) *
    WeilData.upsilonU1 ^ ((card n + (!c).toNat) / 2)

/-- The order of the general linear group of the node `(0, n)` modulo `triangleModulus z ϑ`. -/
def triangleGLCard (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (n : ℕ) : ℕ :=
  card (GL (D.GridIndex z 0 n) (D.triangleModulus z ϑ).ResidueRing)

instance instNeZeroTriangleGLCard (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (n : ℕ) :
    NeZero (triangleGLCard z ϑ n) :=
  ⟨Fintype.card_ne_zero (α := GL (D.GridIndex z 0 n) (D.triangleModulus z ϑ).ResidueRing)⟩

/-- The index set at `(z, a, b)` is `D.GridIndex z a b`. -/
abbrev NodeIndex (p : GridNode) : Type := D.GridIndex p.1 p.2.1 p.2.2

/-- The forms of level `𝔟`, the principal level of `New.Data.gridLevelGen`, at the node
`(true, 0, i)`, the space `Ỹ^i_0`. For `i = m` these are the forms at the start of every path. -/
abbrev GridLevelForm (i : ℕ) : Submodule ℂ (D.GridForm true 0 i) :=
  (D.gridSpace 0 true 0 i).levelFormSubmodule (kernelPair (D.gridParam true 0 0 i) (D.gridSigns true 0 0 i) true)
    (principalLevel (D.GridIndex true 0 i) D.gridLevelGen)

/-! ### Edges and identifications of spaces -/

/-- At a node with i, j ≤ m the two types of its `ThetaLift.Exchange.kernelPair` are cuspidal and
complex conjugates of each other. -/
lemma isConjKernelPair_gridKernel (h_le : i ≤ D.m ∧ j ≤ D.m) :
    IsConjKernelPair (kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j)) := by
  exact ThetaLift.isConjKernelPair_kernelPair_gridParamAt
    (z := z) (i := i) (j := j) (halfGap := D.halfGap) D.basisNumber D.weight
    D.r_add_one D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd h_le.1 h_le.2
    (fun τ ↦ (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 τ))
    (D.nat_le_of_hasLogBound : 500 * (2 * D.n D.m) ^ 3 ≤ D.gap)

/-- The character `New.Data.gridChar` has weight `D.gridWeight c l n`, which is the exponent of `υ`
in it (`⌊card n / 2⌋` or `⌈card n / 2⌉`) minus `D.liftWeight (l + 1)`. Its tame part
`ThetaLift.gridLiftTamePart` is the family of residue characters `ω ^ (l + 1)`, `ω = D.chiMLocal`, times
the tame part of `ϑ ^ (l + 1)` if `c` is true. -/
instance gridChar_hasWeight :
    (gridChar ϑ c l n).HasWeight (D.gridWeight c l n) (gridLiftTamePart D.chiMLocal ϑ.tamePart c l) := by
  have h_weight : (fun τ : D.Φ ↦ gridWeightAt c (card n)
      (D.liftWeight 0 τ + (l + 1) * D.gap)) = D.gridWeight c l n := by
    funext τ
    rw [← D.liftWeight_add 0, Nat.zero_add, New.Data.gridWeight, gridWeightAt]
  have h_char : gridChar ϑ c l n =
      gridLiftChar D.chiZero D.chiM D.gap ϑ.toTameChar c l (card n) := rfl
  rw [h_char, ← h_weight]
  exact gridLiftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap ϑ.toTameChar c l (card n)

/-! ### Transposed lifts and lifts -/

/-- The transposed lift, from forms at `(0, b + 1)` to forms at `(0, b)` of grid z, with the datum
`Exchange.pointDatum` (the indicator of the inclusion matrix), times the cardinality
`triangleGLCard z ϑ b`. -/
def pointTransposedLift (z : Bool) (b : ℕ) : D.GridForm z 0 (b + 1) →ₗ[ℂ] D.GridForm z 0 b :=
  (triangleGLCard z ϑ b : ℂ) •
    modTransposedLift (D.gridSpace 0 z 0 b) (D.gridSpace 0 z 0 (b + 1)) (gridChar ϑ (!z) b)
      (D.gridHarmonic 0 false (!z) b z 0 b 0 (b + 1))
      (pointDatum (triangleModulus z ϑ).ResidueRing)
      (kernelPair (D.gridParam z 0 0 (b + 1)) (D.gridSigns z 0 0 (b + 1)) true)
      (kernelPair (D.gridParam z 0 0 b) (D.gridSigns z 0 0 b) true)

variable {ϑ}

/-- The transposed theta lift (`ThetaLift.Exchange.modTransposedLift`) from forms at `(a, b + 1)` to forms
at `(a, b)` in grid `z`, for the characters `gridChar ϑ (!z) b`. Its Schwartz datum is the indicator
of the matrix `y` modulo `𝔪` at the finite places, and at the infinite places it is given by the
joint harmonic polynomial `gridHarmonic` of the two nodes. -/
def transposedMove
    (y : Matrix (D.GridIndex z a (b + 1)) (D.GridIndex z a b) (gridModulus ϑ).ResidueRing) :
    D.GridForm z a (b + 1) →ₗ[ℂ] D.GridForm z a b :=
  modTransposedLift (D.gridSpace 0 z a b) (D.gridSpace 0 z a (b + 1)) (gridChar ϑ (!z) b)
    (D.gridHarmonic 0 false (!z) b z a b a (b + 1))
    (Pi.single y 1)
    (kernelPair (D.gridParam z 0 a (b + 1)) (D.gridSigns z 0 a (b + 1)) true)
    (kernelPair (D.gridParam z 0 a b) (D.gridSigns z 0 a b) true)

/-- The theta lift (`ThetaLift.Exchange.modLift`) from forms at `(a, b)` to forms at `(a + 1, b)` in grid
`z`, for the characters `gridChar ϑ z a`. Its Schwartz datum is the indicator of the matrix `y`
modulo `𝔪` at the finite places, and at the infinite places it is given by the joint harmonic
polynomial `gridHarmonic` of the two nodes. -/
def liftMove
    (y : Matrix (D.GridIndex z (a + 1) b) (D.GridIndex z a b) (gridModulus ϑ).ResidueRing) :
    D.GridForm z a b →ₗ[ℂ] D.GridForm z (a + 1) b :=
  modLift (D.gridSpace 0 z a b) (D.gridSpace 0 z (a + 1) b) (gridChar ϑ z a)
    (D.gridHarmonic 0 true z a z a b (a + 1) b)
    (Pi.single y 1)
    (kernelPair (D.gridParam z 0 a b) (D.gridSigns z 0 a b) true)
    (kernelPair (D.gridParam z 0 (a + 1) b) (D.gridSigns z 0 (a + 1) b) true)

end GridDefs

end New.Data

namespace ThetaLift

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

/-- Compose the downward and rightward lifts along the path with the matrices from the tuple
on the respective edges. -/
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

open New.Exchange Space

namespace ThetaLift

open Space

section LinePeriod

variable {E n n' : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} {S : Space E n s} {T : Space E n' t}
  {k : Bool → GInf E s → ℂ} {d : Bool} {k' : GInf E t → ℂ}

/-- Pair a form on a space with a translated form on its sum with a line. The
height estimate comes from the orthogonal sum and its reindexing.
Formerly `New.Data.diagonalPeriodForm`. -/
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

end ThetaLift

variable {P : Parameters} {D : Data P}

namespace New.Data

/-- The period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j` along `U(Y^j_j) → U(Ỹ^j_j)`. The
second form is translated by a real point `g` of `U(Ỹ^j_j)` and, on the added line, by the `j`-th
power of `NumberFields.Modulus.flipScalar`, the finite idele `ū / u` with `u` a fixed multiple of the chosen
idele generating `𝔪 = gridModulus ϑ`. -/
def diagonalPeriodForm (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) {j : ℕ} (h : j ≤ D.m)
    (g : GInf D.E (D.gridSigns true 0 j j)) :
    D.GridForm false j j →ₗ[ℂ] D.GridForm true j j →ₗ[ℂ] ℂ :=
  ThetaLift.diagonalLinePeriod
    (isConjKernelPair_gridKernel ⟨h, h⟩) (fun _ ↦ (-1) ^ j)
    (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm h)
    (ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
      (fun _ _ ↦ rfl) j h D.gridDiagEquiv
      (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h))
    ((gridModulus ϑ).flipScalar ^ j) g

variable (D) in
/-- A twist, a conjugate form on `Y_m` and a form on `Ỹ^m_0`, of any levels. -/
abbrev PeriodTriple : Type := (ClassField.MFoldTwist D.E (D.M * D.N) D.m) × D.GridForm false 0 D.m × D.GridForm true 0 D.m

/-- The period `I(Ψ; g)` on the path `Γ`, as a function of a triple `x = (ϑ, y', φ)` of a twist, a
conjugate form on `Y_m` and a form on `Ỹ^m_0`: the sum over the tuples `S` on `Γ` of `Ψ_ϑ(S)` times
the pairing of the images of `y'` and `φ` along the two halves of `Γ`, which end at the diagonal
nodes `(l, l)`, `l = Γ.diagonalIndex`. Here `g` is a real point of `U(Ỹ^l_l)`. -/
def gridPeriod (Γ : TwoGridPath D.m) (Ψ : ∀ ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m), ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ)
    (g : GInf D.E (D.gridSigns true 0 Γ.diagonalIndex Γ.diagonalIndex)) (x : D.PeriodTriple) : ℂ :=
  ∑ S ∈ gridTuplesOn (gridModulus x.1).ResidueRing D.NodeIndex Γ.edges, Ψ x.1 S * diagonalPeriodForm x.1 Γ.diagonalIndex_le g
    ((Γ.half false).formMap S false (D.gridSpace 0 false)
      (fun a i ↦ kernelPair (D.gridParam false 0 a i) (D.gridSigns false 0 a i) true)
      (fun a i ↦ transposedMove (D := D) (ϑ := x.1) (z := false) (a := a) (b := i))
      (fun a i ↦ liftMove (D := D) (ϑ := x.1) (z := false) (a := a) (b := i)) x.2.1)
    ((Γ.half true).formMap S true (D.gridSpace 0 true)
      (fun a i ↦ kernelPair (D.gridParam true 0 a i) (D.gridSigns true 0 a i) true)
      (fun a i ↦ transposedMove (D := D) (ϑ := x.1) (z := true) (a := a) (b := i))
      (fun a i ↦ liftMove (D := D) (ϑ := x.1) (z := true) (a := a) (b := i)) x.2.2)

end New.Data

end

end
