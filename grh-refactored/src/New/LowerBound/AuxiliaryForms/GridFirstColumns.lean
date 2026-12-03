module

public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors
public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex

public import New.LowerBound.AuxiliaryForms.FirstColumnDiagonalPeriods
public import Representations.FiniteGL.FiniteRingCounts
public import New.LowerBound.GridPaths.PathData
public import New.LowerBound.Chain.Moduli
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import New.AutomorphicForm.Levels.TwistLevelContainment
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
public import New.ThetaLift.UpperRow.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.ThetaLift.UpperRow.ColumnLiftData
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
public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks

/-!
# Path data for the first columns

The first path descends the two first columns from their far ends to the diagonal
at the origin. Its point datum is the product of the edge indicators for reduction
to the standard inclusion. The path datum is the character-weighted sum of the
translates of this point datum over the product of the node-level cosets.
The diagonal period of the two chains of transposed lifts equals the path period
of this datum times the product of level factors.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

noncomputable section

namespace New.Data

section GridFirstColumns

open Function Matrix Fintype Finset Exchange Rows Subgroup MulAction Equiv

variable {P : Parameters} {D : Data P}

/-! ### The point data -/

/-- The point datum of the edge from `(0, b)` to `(0, b + 1)`, regarded modulo `𝔪`: the
indicator of the matrices that reduce to the standard inclusion modulo `𝔪₀` in the grid of the
`Y` and modulo `𝔟` in that of the `Ỹ`. -/
def edgePointDatum {ϑ : D.MFoldTwist} (z : Bool) (b : ℕ)
    (y : Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing) :
    ℂ :=
  pointDatum (triangleModulus z ϑ).ResidueRing (y.map (reduceToTriangle ϑ z))

/-- The product of the point data `edgePointDatum` of the edges from `(0, b)` to `(0, m)` in the
grid `z`, at the matrices of `S`: the indicator that each of these matrices reduces to the standard
inclusion modulo `triangleModulus z ϑ`. -/
def columnPointDatum {ϑ : D.MFoldTwist} (z : Bool) (b : ℕ) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) : ℂ :=
  ∏ i ∈ Ico b D.m, edgePointDatum z i (S (columnEdge z 0 i))

/-- The product `Ψ¹` of the point data of the edges of the first path. -/
def firstPointDatum {ϑ : D.MFoldTwist} (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) : ℂ :=
  columnPointDatum false 0 S * columnPointDatum true 0 S

/-- The product of the point data from `(0, b)` to `(0, m)` depends only on the matrices of the
edges between these two nodes. -/
lemma columnPointDatum_congr {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} {S S' : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex}
    (hS : ∀ i ∈ Ico b D.m, S (columnEdge z 0 i) = S' (columnEdge z 0 i)) :
    columnPointDatum z b S = columnPointDatum z b S' :=
  prod_congr rfl fun i hi ↦ by rw [hS i hi]

/-- A value of `Ψ¹` is `0` or `1`, so it is a sum of at most one root of unity. -/
lemma isSumOfRootsOfUnity_firstPointDatum {ϑ : D.MFoldTwist} (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
    IsSumOfRootsOfUnity 1 (firstPointDatum S) := by
  by_cases hS : firstPointDatum S = 0
  · simpa only [hS] using IsSumOfRootsOfUnity.zero
  have h_one (z : Bool) (hz : columnPointDatum z 0 S ≠ 0) : columnPointDatum z 0 S = 1 :=
    prod_eq_one fun i hi ↦ by grind [edgePointDatum, prod_ne_zero_iff.1 hz i hi]
  rw [firstPointDatum, h_one _ (left_ne_zero_of_mul hS), h_one _ (right_ne_zero_of_mul hS), mul_one]
  exact .of_isOfFinOrder .one

/-- Let `y` be a matrix modulo `𝔪 = gridModulus ϑ` from the space `Y_b` at the node `(false, 0, b)`
to `Y_(b+1)`. If `edgePointDatum false b y` is nonzero, that is, `y` reduces to the standard
inclusion modulo `𝔪₀ = triangleModulus false ϑ`, then `y` has a left inverse modulo `𝔪`, because
`𝔪₀` and `𝔪` have the same primes. -/
lemma hasLeftInv_of_edgePointDatum_ne_zero {ϑ : D.MFoldTwist} {b : ℕ}
    {y : Matrix (D.NodeIndex (false, 0, b + 1)) (D.NodeIndex (false, 0, b))
      (gridModulus ϑ).ResidueRing} (hy : edgePointDatum false b y ≠ 0) : HasLeftInv y := by
  -- The transposed inclusion times `y` reduces to `1`, so it is invertible. (`erw`: the index
  -- set at `(0, b + 1)` is the sum of that at `(0, b)` and a finite set only by definition.)
  let J : Matrix (D.NodeIndex (false, 0, b + 1)) (D.NodeIndex (false, 0, b))
      (gridModulus ϑ).ResidueRing := inclMatrix _ .inl
  have h_red : y.map (reduceToTriangle ϑ false) = inclMatrix _ .inl := Pi.support_single_subset hy
  have h_unit : IsUnit (Jᵀ * y) := isUnit_of_mapMatrix (reduceToTriangle ϑ false) <| by
    simp only [J, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map]
    erw [h_red, map_inclMatrix, inclMatrix_transpose_mul_self .inl]
    exact isUnit_one
  exact ⟨_ * Jᵀ, (Matrix.mul_assoc ..).trans h_unit.val_inv_mul⟩

/-! ### The period -/

/-- Both `pointTransposedLift` and `transposedMove y` are transposed theta lifts from forms at
`(0, b + 1)` to forms at `(0, b)` of the grid `z`. The datum of the first is the indicator of the
inclusion matrix modulo `triangleModulus z ϑ`, scaled by the order `triangleGLCard z ϑ b`; that of
the second is the indicator of the single matrix `y` modulo `𝔪`. The first is `triangleGLCard z ϑ b`
times the sum of the second over `y`, weighted by the point datum `edgePointDatum` of the edge. -/
lemma pointTransposedLift_eq_sum {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} :
    pointTransposedLift ϑ z b = (triangleGLCard z ϑ b : ℂ) •
      ∑ y : Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing,
        edgePointDatum z b y • transposedMove (ϑ := ϑ) y := by
  -- Pull the datum back along the reduction from `𝔪`, then expand it in indicator functions;
  -- `rfl` identifies the pullback with `edgePointDatum` and each summand with `transposedMove`.
  erw [pointTransposedLift, modTransposedLift, ← modDatum_factor, modDatum_eq_sum]
  simp only [map_sum, map_smul]
  rfl

/-- Let `b ≤ m = D.m` and take the first column of the grid `z` from `(0, m)` down to `(0, b)`. With
`π_M = D.piM`, `𝔟 = π_M ^ D.natB` and `Q` the product of the places of `ϑ`, the modulus
`triangleModulus z ϑ` is `π_M Q` for `false` and `𝔟` for `true`, and `triangleGLCard z ϑ i` is the
order of `GL` of the node `(0, i)` modulo it. The composite `transposedChain ϑ z b` of the
transposed theta lifts `pointTransposedLift` along the column is the product of these orders,
`b ≤ i < m`, times a sum over the tuples `S` of matrices modulo `𝔪 = 𝔟Q` on its edges: the composite
`formMap` of the transposed lifts whose data are the single matrices of `S`, weighted by the
indicator `columnPointDatum z b S` that each matrix reduces to the standard inclusion modulo
`triangleModulus z ϑ`. -/
lemma transposedChain_eq_sum {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} (hb : b ≤ D.m) :
    transposedChain ϑ z b = (∏ i ∈ Ico b D.m, (triangleGLCard z ϑ i : ℂ)) •
      ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex ((GridPath.column hb).edges z),
        columnPointDatum z b S • (GridPath.column hb).formMap S z := by
  induction hb using Nat.decreasingInduction with
  | self => simp [transposedChain_self, GridPath.column_self, GridPath.edges, GridPath.formMap, ThetaLift.gridPathFormMap,
      gridTuplesOn_empty, columnPointDatum]
  | of_succ b hb ih =>
    -- The factors and the maps of the later edges do not see the matrix `y` of the new edge.
    let M := Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing
    have h_new : columnEdge z 0 b ∉ (GridPath.column hb).edges z := by simp [GridPath.edges_column]
    have h_datum (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (y : M) :
        columnPointDatum z b (update S (columnEdge z 0 b) y) =
          edgePointDatum z b y * columnPointDatum z (b + 1) S := by
      rw [columnPointDatum, prod_eq_prod_Ico_succ_bot hb, update_self]
      exact congrArg _ (columnPointDatum_congr (by grind))
    have h_map (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (y : M) :
        (GridPath.column hb).formMap (update S (columnEdge z 0 b) y) z =
          (GridPath.column hb).formMap S z := GridPath.formMap_congr _ (by grind)
    simp [GridPath.formMap] at h_map
    rw [transposedChain_of_lt ϑ hb, ih, pointTransposedLift_eq_sum, GridPath.column_of_lt hb,
      GridPath.edges,
      sum_gridTuplesOn_insert h_new, sum_comm, prod_eq_prod_Ico_succ_bot hb]
    ext φ : 1
    simp [GridPath.formMap, ThetaLift.gridPathFormMap, h_datum, h_map, smul_sum, smul_smul, mul_assoc, mul_left_comm]

/-- In the grid of the `Ỹ` the iterated transposed lifts `transposedChain` along the first column do
not depend on the twist. -/
lemma transposedChain_one_true_eq_transposedChain {b : ℕ} (ϑ : D.MFoldTwist) (hb : b ≤ D.m) :
    D.transposedChain 1 true b = transposedChain ϑ true b := by
  induction hb using Nat.decreasingInduction with
  | self => rw [transposedChain_self, transposedChain_self]
  | of_succ b hb ih => rw [transposedChain_of_lt 1 hb, transposedChain_of_lt ϑ hb, ih,
      show D.pointTransposedLift 1 true b = pointTransposedLift ϑ true b from rfl]

/-- Let `ϑ` be an m-fold twist (`MFoldTwist`), `y'` a conjugate form on `Y_m` and `φ` a form on
`Ỹ^m_0`. Move them to `Y₀` and `Ỹ^0_0` by `transposedChain`, the composites of transposed theta
lifts down the first columns of the two grids `Y` (`false`) and `Ỹ` (`true`). The pairing of the
images by a bilinear form `B` equals a product times a sum. The product runs over `i < D.m` and both
grids `z` of `triangleGLCard z ϑ i`, the order of `GL` at the node `(z, 0, i)` modulo
`triangleModulus z ϑ`. The sum runs over the tuples of matrices modulo `gridModulus ϑ`
supported on the edges of `TwoGridPath.first D.m`, which goes down both first columns. Its term is
`firstPointDatum S`, the indicator that each matrix reduces to the standard inclusion modulo
`triangleModulus z ϑ`, times `B` of the two forms mapped down the columns by `S` (`formMap`). -/
lemma pairing_transposedChain_eq_sum {ϑ : D.MFoldTwist}
    (B : D.GridForm false 0 0 →ₗ[ℂ] D.GridForm true 0 0 →ₗ[ℂ] ℂ)
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    B (transposedChain ϑ false 0 y') (D.transposedChain 1 true 0 φ) =
      (∏ i ∈ range D.m, (triangleGLCard false ϑ i : ℂ) * triangleGLCard true ϑ i) *
        ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.first D.m).edges, firstPointDatum S *
          B ((GridPath.column D.m.zero_le).formMap S false y')
            ((GridPath.column D.m.zero_le).formMap S true φ) := by
  set p : GridPath 0 D.m 0 0 := .column D.m.zero_le
  have h_disjoint : Disjoint (p.edges false) (p.edges true) := p.disjoint_edges_of_ne p Bool.false_ne_true
  have h_glue_true (S S' : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
      ∀ e ∈ p.edges true, (p.edges false).piecewise S S' e = S' e :=
    fun e he ↦ piecewise_eq_of_notMem _ _ _ (disjoint_right.1 h_disjoint he)
  have h_mem (z : Bool) : ∀ i ∈ Ico 0 D.m, columnEdge z 0 i ∈ p.edges z := by
    simp +contextual [p, GridPath.edges_column]
  -- Of a tuple glued from `S` and `S'` the column of the `Y` sees `S`, that of the `Ỹ` sees `S'`.
  have h_datum (S S' : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) : firstPointDatum ((p.edges false).piecewise S S') =
      columnPointDatum false 0 S * columnPointDatum true 0 S' := by
    rw [firstPointDatum, columnPointDatum_congr fun i hi ↦ h_glue_true S S' _ (h_mem true i hi),
      columnPointDatum_congr fun i hi ↦ piecewise_eq_of_mem _ _ _ (h_mem false i hi)]
  have h_formMap_false (S S' : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
      p.formMap ((p.edges false).piecewise S S') false = p.formMap S false :=
    p.formMap_congr fun e ↦ piecewise_eq_of_mem _ S S'
  have h_sum : ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (p.edges false ∪ p.edges true),
        firstPointDatum S * B (p.formMap S false y') (p.formMap S true φ) =
      B ((∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (p.edges false), columnPointDatum false 0 S • p.formMap S false) y')
        ((∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (p.edges true), columnPointDatum true 0 S • p.formMap S true) φ) := by
    rw [sum_gridTuplesOn_union h_disjoint, sum_comm]
    simp [h_datum, h_formMap_false, p.formMap_congr (h_glue_true _ _), mul_sum, mul_assoc,
      mul_left_comm]
  rw [show (TwoGridPath.first D.m).edges = p.edges false ∪ p.edges true from rfl, h_sum,
    transposedChain_one_true_eq_transposedChain ϑ zero_le, transposedChain_eq_sum zero_le,
      transposedChain_eq_sum zero_le,
      range_eq_Ico]
  simp only [prod_mul_distrib, LinearMap.smul_apply, map_smul, smul_eq_mul, p, mul_assoc,
    mul_left_comm]

/-! ### Invariance -/

-- Keeps definitional checks from unfolding the finite sums.
/-- Let `k` be an invertible matrix modulo `gridModulus ϑ = 𝔟Q` in the level `gridNodeResidueLevel` at a node
`(z, 0, i)` of the first column: the trivial subgroup for `z = false`, the kernel of reduction
modulo `𝔟` for `z = true`. Then `k` reduces to `1` under `reduceToTriangle ϑ z`, the reduction
modulo `π_M Q` for `z = false` and modulo `𝔟` for `z = true`, and for any `b` the character
`gridEdgeResidueCharacter` of the edge from `(z, 0, b)` to `(z, 0, b + 1)` is `1` at the determinant of `k`. -/
lemma map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel {ϑ : D.MFoldTwist} {z : Bool} {b i : ℕ}
    {k : GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing}
    (hk : k ∈ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i)) :
    k.map (reduceToTriangle ϑ z) = 1 ∧ gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart) (columnEdge z 0 b) k.val.det = 1 := by
  cases z
  · -- For `z = false` the level is trivial.
    simp [show k = 1 by simpa [gridNodeResidueLevel] using hk]
  -- For `z = true` the character is untwisted, so it may be read at the modulus of the trivial
  -- twist, where `k` is `1`.
  replace hk : k.map (reduceToTriangle ϑ true) = 1 := by simpa [gridNodeResidueLevel] using hk
  obtain ⟨k₀, rfl⟩ := reductionGL_surjective k
  have hk₀ : (D.gridModulus 1).reductionGL k₀ = 1 :=
    (Units.ext Modulus.factor_reductionGL).symm.trans hk
  -- Both sides are the value at `k₀` of the adelic character `gridChar`, in which the twist
  -- does not enter.
  have h_char : gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart) (columnEdge true 0 b) ((gridModulus ϑ).reductionGL k₀).1.det =
      (D.gridModulus 1).charOfTamePart (gridLiftTamePart D.chiMLocal (1 : D.MFoldTwist).tamePart false b)
        ((D.gridModulus 1).reductionGL k₀).1.det :=
    (gridChar_det (ϑ := ϑ) false b Unit 1 k₀).symm.trans (gridChar_det (ϑ := 1) false b Unit 1 k₀)
  exact ⟨hk, by simp [h_char, hk₀]⟩

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ`, one at each node, whose
members on the first path (the nodes `(z, 0, i)`, `i ≤ D.m`) lie in `gridNodeResidueLevel`: they are `1` for
`z = false` and `1` modulo `D.piM ^ D.natB` for `z = true`. Then `g` fixes `Ψ¹ = firstPointDatum`,
the indicator that each matrix of the path reduces to the standard inclusion, under the action on
functions of tuples: the matrix from `p` to `q` becomes `(g q)⁻¹ * S (p, q) * g p`, and the value
is multiplied by the product of the characters of the edges at `det (g q) / det (g p)`. -/
lemma firstPointDatum_invariant {ϑ : D.MFoldTwist} {g : GridNodeFamily (gridModulus ϑ).ResidueRing D.NodeIndex}
    (hg : ∀ z : Bool, ∀ i ≤ D.m, g (z, 0, i) ∈ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i)) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
    ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
      (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) g (TwoGridPath.first D.m).edges * firstPointDatum (ThetaLift.gridTupleAction (ι := D.NodeIndex) g S) =
      firstPointDatum S := by
  have h_char : ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
    (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) g (TwoGridPath.first D.m).edges = 1 := prod_eq_one fun e he ↦ by
    obtain ⟨z, i, hi, rfl⟩ := TwoGridPath.mem_edges_first.1 he
    simp [(map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (hg z i hi.le)).2,
      (map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (hg z (i + 1) hi)).2]
  have h_red (z : Bool) (j : ℕ) (hj : j ≤ D.m) : (g (z, 0, j)).map (reduceToTriangle ϑ z) = 1 :=
    (map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (b := 0) (hg z j hj)).1
  have h_column (z : Bool) : columnPointDatum z 0 (ThetaLift.gridTupleAction (ι := D.NodeIndex) g S) = columnPointDatum z 0 S := by
    refine prod_congr rfl fun i hi ↦ ?_
    replace hi : i < D.m := (mem_Ico.1 hi).2
    -- `-coe_units_inv` keeps the inverse a unit, so that the map passes through it.
    simp [edgePointDatum, ThetaLift.gridTupleAction, Matrix.map_mul, -coe_units_inv,
      ← GeneralLinearGroup.val_map_apply, h_red z i hi.le, h_red z (i + 1) hi]
  simp [h_char, firstPointDatum, h_column]

/-- The cosets of the level `gridNodeResidueLevel` at a node form a finite type. -/
instance fintypeQuotientNodeLevel {ϑ : D.MFoldTwist} (z : Bool) (a b : ℕ) :
    Fintype (GL (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ⧸ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, a, b)) :=
  .ofFinite _

/-- A coset of the level `gridNodeResidueLevel` for each of the spaces `Y_i` and `Ỹ^i_0` with `i < m`: of the
level `𝔪` at `Y_i` and of the level `𝔟` at `Ỹ^i_0`.
The abbreviation exposes the product of quotients to finite-type inference and to the
coordinatewise permutation used in the invariance proof. -/
abbrev LevelCosets (ϑ : D.MFoldTwist) : Type :=
  ∀ p : Bool × Fin D.m,
    GL (D.NodeIndex (p.1, 0, p.2)) (gridModulus ϑ).ResidueRing ⧸ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (p.1, 0, p.2)

/-- Representatives of the cosets `x`, extended by `1` to the other spaces.
In the path datum, changes of representative are absorbed by the node levels, whose
action is trivial on the character-weighted point datum. -/
def LevelCosets.out {ϑ : D.MFoldTwist} (x : LevelCosets ϑ) : GridNodeFamily (gridModulus ϑ).ResidueRing D.NodeIndex
  | (z, 0, i) => if h : i < D.m then (x (z, ⟨i, h⟩)).out else 1
  | _ => 1

/-- The family by which the cosets `x` translate: the representatives, except that `Ỹ^0_0`
moves with `Y^0_0`. -/
def LevelCosets.family {ϑ : D.MFoldTwist} (x : LevelCosets ϑ) : GridNodeFamily (gridModulus ϑ).ResidueRing D.NodeIndex :=
  update x.out (true, 0, 0) (blockInlGL (D.gridDiagEquiv 0) (x.out (false, 0, 0)))

/-- The sum `Ψ⁰` of the translates of `Ψ¹` over the coset families, each weighted by the
characters of the edges. The coset at `Ỹ^0_0` does not act, so each translate is counted a constant
number of times. -/
def firstPathDatum (ϑ : D.MFoldTwist) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) : ℂ :=
  ∑ x : LevelCosets ϑ, ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
    (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) x.family (TwoGridPath.first D.m).edges *
    firstPointDatum (ThetaLift.gridTupleAction (ι := D.NodeIndex) x.family S)

/-- Let `g` be an admissible family of invertible matrices modulo `gridModulus ϑ`: it is `1` at
`(false, 0, D.m)`, is `1` modulo `D.piM ^ D.natB` at `(true, 0, D.m)`, and at `(true, a, a)` is the
block sum of `g (false, a, a)` with `1`. Then `g` fixes `Ψ⁰ = firstPathDatum ϑ` under translation
of the matrices (`gridTupleAction`) followed by multiplication by the product `gridEdgeCharProd` of the
characters of the edges, because `Ψ⁰` is the sum of the translates of the indicator
`firstPointDatum` over cosets of the levels `gridNodeResidueLevel`, and `g` permutes these cosets. -/
lemma firstPathDatum_invariant {ϑ : D.MFoldTwist} {g : GridNodeFamily (gridModulus ϑ).ResidueRing D.NodeIndex} (hg : g ∈ gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
    (fun z ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
    (fun a ↦ blockInlGL (D.gridDiagEquiv a)))
    (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
    ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
      (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) g (TwoGridPath.first D.m).edges * firstPathDatum ϑ (ThetaLift.gridTupleAction (ι := D.NodeIndex) g S) =
      firstPathDatum ϑ S := by
  obtain ⟨hg_end, hg_diag⟩ : (∀ z : Bool, g (z, 0, D.m) ∈ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m)) ∧
      ∀ a : ℕ, g (true, a, a) = blockInlGL (D.gridDiagEquiv a) (g (false, a, a)) := hg
  let σ : LevelCosets ϑ ≃ LevelCosets ϑ := piCongrRight fun p ↦ toPerm (g (p.1, 0, p.2))
  -- Reindex the translates by `σ`: the family of `σ x` and `g` times that of `x` differ by a
  -- family in the levels, which fixes `Ψ¹`.
  rw [firstPathDatum, firstPathDatum, mul_sum,
    ← σ.sum_comp fun y ↦ _ * firstPointDatum (ThetaLift.gridTupleAction (ι := D.NodeIndex) y.family S)]
  refine sum_congr rfl fun x _ ↦ ?_
  have h_coset (z : Bool) (i : ℕ) (hi : i ≤ D.m) :
      ((σ x).out (z, 0, i))⁻¹ * (g (z, 0, i) * x.out (z, 0, i)) ∈ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i) := by
    obtain rfl | hi := hi.eq_or_lt
    · simp [LevelCosets.out, hg_end]
    · simp [LevelCosets.out, ← QuotientGroup.eq, σ, ← Quotient.mk_smul_out, hi]
  -- The level at `Y^0_0` is trivial, so the component at `Ỹ^0_0` is `1`.
  have h_zero : ((σ x).out (false, 0, 0))⁻¹ * (g (false, 0, 0) * x.out (false, 0, 0)) = 1 :=
    mem_bot.1 (h_coset false 0 D.m.zero_le)
  have h_level (z : Bool) (i : ℕ) (hi : i ≤ D.m) :
      ((σ x).family⁻¹ * (g * x.family)) (z, 0, i) ∈ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i) := by
    by_cases h_corner : ((z, 0, i) : GridNode) = (true, 0, 0)
    · cases h_corner
      simp [LevelCosets.family, hg_diag, ← map_inv, ← map_mul, h_zero, Prod.mk_one_one]
    · simp [LevelCosets.family, h_coset z i hi, h_corner]
  rw [← firstPointDatum_invariant h_level (ThetaLift.gridTupleAction (ι := D.NodeIndex) (σ x).family S)]
  simp only [← mul_assoc, ← ThetaLift.gridEdgeCharProd_mul,
    ← ThetaLift.gridTupleAction_mul, mul_inv_cancel, one_mul]

/-- The number of coset families `LevelCosets ϑ` is at most `edgeMatrixCountBound ϑ ^ (2 * D.m)`.
`edgeMatrixCountBound ϑ` bounds the number of matrices modulo `gridModulus ϑ` of an edge between
nodes of index at most `D.m`. -/
lemma card_levelCosets_le {ϑ : D.MFoldTwist} :
    card (LevelCosets ϑ) ≤ edgeMatrixCountBound ϑ ^ (2 * D.m) := by
  rw [Fintype.card_pi]
  refine (prod_le_pow_card univ _ (edgeMatrixCountBound ϑ) fun ⟨z, i⟩ _ ↦ ?_).trans_eq (by simp)
  calc _ ≤ card (GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing) :=
        card_le_of_surjective _ QuotientGroup.mk_surjective
    _ ≤ card (Matrix (D.NodeIndex (z, 0, i)) (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing) :=
        card_le_of_injective _ Units.val_injective
    _ ≤ edgeMatrixCountBound ϑ := card_matrix_le_edgeMatrixCountBound (by simp) (by simp)

/-- Put `m = D.m`. The function `Ψ⁰ = firstPathDatum ϑ`, the weighted sum of the translates of the
indicator `firstPointDatum`, is a path datum on the first path, the edges from `(z, 0, i)` to
`(z, 0, i + 1)` with `i < m`. Its values are sums of at most `N ^ (2 m)` roots of unity, where
`N = edgeMatrixCountBound ϑ` bounds the number of matrices modulo `gridModulus ϑ` between two nodes
with indices at most `m`. -/
lemma isPathDatum_firstPathDatum (ϑ : D.MFoldTwist) :
    ThetaLift.IsGridPathDatum
      (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
        (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
        (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
      (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges
      (firstPathDatum ϑ) where
  dependsOn S S' hS := by
    have h_column (x : LevelCosets ϑ) (z : Bool) : columnPointDatum z 0 (ThetaLift.gridTupleAction (ι := D.NodeIndex) x.family S) =
        columnPointDatum z 0 (ThetaLift.gridTupleAction (ι := D.NodeIndex) x.family S') :=
      columnPointDatum_congr fun i hi ↦ by
        simp only [ThetaLift.gridTupleAction]
        rw [hS _ (TwoGridPath.mem_edges_first.2 ⟨z, i, (mem_Ico.1 hi).2, rfl⟩)]
    simp only [firstPathDatum, firstPointDatum, h_column]
  invariant _ := firstPathDatum_invariant
  hasLeftInv S hS e he h_vertical := by
    -- Some translate of `Ψ¹` is nonzero at `S`, and translation keeps split injectivity.
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨z, i, hi, rfl⟩ := TwoGridPath.mem_edges_first.1 he
    obtain rfl : z = false := by simpa [IsGridVerticalEdge] using h_vertical
    have h_false : columnPointDatum false 0 (ThetaLift.gridTupleAction (ι := D.NodeIndex) x.family S) ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul hx)
    obtain ⟨L, hL⟩ : HasLeftInv (ThetaLift.gridTupleAction (ι := D.NodeIndex) x.family S (columnEdge false 0 i)) :=
      hasLeftInv_of_edgePointDatum_ne_zero (prod_ne_zero_iff.1 h_false i (by simpa))
    refine ⟨(x.family (false, 0, i)).1 * L * (x.family (false, 0, i + 1))⁻¹.1, ?_⟩
    -- Conjugate the equation of the left inverse `L` by the matrix at `(0, i)`.
    simpa [ThetaLift.gridTupleAction, Matrix.mul_assoc] using congrArg
      (fun M ↦ (x.family (false, 0, i)).1 * M * (x.family (false, 0, i))⁻¹.1) hL
  isSumOfRootsOfUnity S := by
    have h_sum : IsSumOfRootsOfUnity (card (LevelCosets ϑ) * 1) (firstPathDatum ϑ S) := .sum fun x ↦
      (isSumOfRootsOfUnity_firstPointDatum _).mul_left (ThetaLift.isOfFinOrder_gridEdgeCharProd (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) _ _)
    exact h_sum.mono (by simpa using card_levelCosets_le)

/-- For a tuple `S` of matrices let `periodAt S` be the period, for the twist `ϑ` and at the real
point `gInf`, of the images under `formMap S` down the first columns of a conjugate form `y'` on
`Y_m` and a form `φ` on `Ỹ^m_0`. The sum of `periodAt` over the tuples on the first path weighted by
`Ψ⁰` is the cardinality of `LevelCosets ϑ` times the sum weighted by `Ψ¹`, because every translate
of `Ψ¹` gives the same sum. -/
lemma sum_firstPathDatum_mul {ϑ : D.MFoldTwist} (gInf : GInf D.E (D.gridSigns true 0 0 0))
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    let periodAt (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) : ℂ := diagonalPeriodForm ϑ zero_le gInf
      ((GridPath.column D.m.zero_le).formMap S false y')
      ((GridPath.column D.m.zero_le).formMap S true φ)
    ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.first D.m).edges, firstPathDatum ϑ S * periodAt S =
      card (LevelCosets ϑ) * ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.first D.m).edges,
        firstPointDatum S * periodAt S := by
  intro periodAt
  set pathEdges : Finset (GridNode × GridNode) := (TwoGridPath.first D.m).edges
  have h_end (x : LevelCosets ϑ) (z : Bool) : x.family (z, 0, D.m) = 1 := by
    simp [LevelCosets.family, LevelCosets.out, m_eq_two_mul_varrho_add_two]
  have h_diag (x : LevelCosets ϑ) :
      x.family (true, 0, 0) = blockInlGL (D.gridDiagEquiv 0) (x.family (false, 0, 0)) := by
    simp [LevelCosets.family]
  have h_period (x : LevelCosets ϑ) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
      periodAt (ThetaLift.gridTupleAction (ι := D.NodeIndex) x.family S) = ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
        (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) x.family pathEdges * periodAt S :=
    diagonalPeriodForm_tupleAction (h_end x) (h_diag x) gInf y' φ S
  have h_translate (x : LevelCosets ϑ) : ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex pathEdges,
      ThetaLift.gridEdgeCharProd (ι := D.NodeIndex)
        (gridEdgeResidueCharacter (gridModulus ϑ) (gridLiftTamePart D.chiMLocal ϑ.tamePart)) x.family pathEdges * firstPointDatum (ThetaLift.gridTupleAction (ι := D.NodeIndex) x.family S) * periodAt S =
        ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex pathEdges, firstPointDatum S * periodAt S := by
    rw [← sum_gridTuplesOn_gridTupleAction x.family fun S ↦ firstPointDatum S * periodAt S]
    simp only [h_period, mul_assoc, mul_left_comm]
  simp only [firstPathDatum, sum_mul]
  rw [sum_comm, sum_eq_card_nsmul fun x _ ↦ h_translate x, card_univ, nsmul_eq_mul]

/-- The number of coset families `LevelCosets` is the product of the indices `levelIndex` of the
levels of the nodes `(0, i)` in the grid of the `Y` and of the orders `triangleGLCard` in that of
the `Ỹ`, over `i < m`. -/
lemma card_levelCosets_eq (ϑ : D.MFoldTwist) : (card (LevelCosets ϑ) : ℂ) =
    ∏ i ∈ range D.m, levelIndex ϑ false 0 i * triangleGLCard true ϑ i := by
  have h_index (z : Bool) (i : ℕ) : (card (GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing ⧸
      gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i)) : ℂ) = levelIndex ϑ z 0 i := by
    rw [levelIndex, index_eq_card, Nat.card_eq_fintype_card]
  have h_true (i : ℕ) : levelIndex ϑ true 0 i = triangleGLCard true ϑ i := by
    rw [triangleGLCard_eq_card, levelIndex,
      index_gridNodeResidueLevel_of_ne_firstColumn (ι := D.NodeIndex)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true) (Or.inl rfl),
      Nat.card_eq_fintype_card]
  rw [Fintype.card_pi, Nat.cast_prod, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  simp only [h_index, h_true, prod_range, prod_mul_distrib]

/-- Let `y'` be a conjugate form on `Y_m`, `φ` a form on `Ỹ^m_0`, and `g` a real point of the
unitary group of `Ỹ^0_0`. Move `y'` and `φ` down the first columns by the composites
`transposedChain` of transposed theta lifts, `y'` at the twist `ϑ` and `φ` at the trivial twist `1`.
The period at `g` of the images is a constant, independent of `ϑ`, times `gridPeriod` of
`Ψ⁰ = firstPathDatum` at `(ϑ, y', φ)`: the sum over the tuples `S` on the first path of `Ψ⁰ ϑ S`
times the period at `g` of the images of `y'` and `φ` under the matrices of `S`. -/
lemma diagonalPeriodForm_transposedChain_eq
    (ϑ : D.MFoldTwist) (g : GInf D.E (D.gridSigns true 0 0 0))
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y') (D.transposedChain 1 true 0 φ) =
      ThetaLift.firstPathLevelFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m D.Y * gridPeriod (.first D.m) firstPathDatum g (ϑ, y', φ) := by
  have h_period : gridPeriod (.first D.m) firstPathDatum g (ϑ, y', φ) =
      card (LevelCosets ϑ) * ∑ S ∈ gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.first D.m).edges, firstPointDatum S *
        diagonalPeriodForm ϑ zero_le g ((GridPath.column D.m.zero_le).formMap S false y')
          ((GridPath.column D.m.zero_le).formMap S true φ) :=
    sum_firstPathDatum_mul g y' φ
  -- The period of `Ψ⁰` is the number of coset families times that of `Ψ¹`. This number is the
  -- product of the indices of the levels, and the orders for the `Y` are `κ i` times the indices.
  -- The twist contributes the same factor to the cardinalities of both residue rings.
  have h_ratio : (card (D.triangleModulus false 1).ResidueRing : ℂ) / card (D.gridModulus 1).ResidueRing =
      card (D.triangleModulus false ϑ).ResidueRing / (card (D.gridModulus ϑ).ResidueRing : ℂ) := by
    simp [card_residueRing_twistModulus, mul_div_mul_right, prod_eq_zero_iff]
  have h_level (i : ℕ) : D.triangleGLCard false ϑ i = ThetaLift.triangleLevelFactor (D.triangleModulus false 1) (D.gridModulus 1) (D.Y i) * levelIndex ϑ false 0 i := by
    rw [ThetaLift.triangleLevelFactor, h_ratio, levelIndex,
      index_gridNodeResidueLevel_firstColumn (ι := D.NodeIndex)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true),
      Nat.card_eq_fintype_card, triangleGLCard_eq_card]
    exact MatrixAlgebra.card_generalLinearGroup_eq_of_surjective_localRingHom (n := D.Y i)
      (reduceToTriangle ϑ false) (Ideal.Quotient.factor_surjective _)
  rw [h_period, card_levelCosets_eq, pairing_transposedChain_eq_sum]
  simp only [ThetaLift.firstPathLevelFactor, h_level, prod_mul_distrib, mul_assoc]

end GridFirstColumns

end New.Data

end
