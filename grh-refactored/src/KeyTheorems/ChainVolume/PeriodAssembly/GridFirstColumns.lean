module

public import AutomorphicTheory.ThetaLift.PathPeriods.GridFormMaps
public import AutomorphicTheory.ThetaLift.Grid.PointData
public import AutomorphicTheory.ThetaLift.Grid.SupportedGridTuples
public import Representations.DiscreteSeries.YoungDiagram.General.GridIndices
public import AutomorphicTheory.ThetaLift.Grid.FirstPathData
public import AutomorphicTheory.ThetaLift.PathPeriods.FirstPathPairing
public import AutomorphicTheory.ThetaLift.Weil.ReducedPointLift
public import AutomorphicTheory.ThetaLift.PathPeriods.PeriodFactors
public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.ResidueDeterminant

public import KeyTheorems.ChainVolume.GridPaths.FirstColumnDiagonalPeriods
public import Representations.FiniteGL.FiniteRingCounts
public import KeyTheorems.ChainVolume.Chain.Moduli
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant
public import Representations.DiscreteSeries.YoungDiagram.Indices.LabelsAndIndexTypes
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import KeyTheorems.ChainVolume.GridPaths.GridLevelFactors
public import KeyTheorems.ChainVolume.GridPaths.FirstPathAdmissibility
public import KeyTheorems.ChainVolume.GridPaths.MatrixTuples
public import KeyTheorems.ChainVolume.GridPaths.PathData

/-!
# Path data for the first columns

The first path descends the two first columns from their far ends to the diagonal
at the origin. Its point datum is the product of the edge indicators for reduction
to the standard inclusion. The path datum is the character-weighted sum of the
translates of this point datum over the product of the node-level cosets.
The diagonal period of the two chains of transposed lifts equals the path period
of this datum times the product of level factors.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift GoodTwists

@[expose] public section


open Selmer

open ThetaLift.Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open GoodTwists

open Exchange

noncomputable section

namespace ThetaLift

open Finset Matrix in
/-- Read the supported point datum and the two column maps as a sum over the matrices
listed in step order on the two columns. -/
lemma sum_firstPointDatum_eq_sum_descendingChainPairings
    {E R : Type} [Field E] [CMType E] [CommRing R] [Fintype R]
    {A : Bool → Type} [∀ z, CommRing (A z)] [∀ z, DecidableEq (A z)]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] (m : ℕ)
    {sgn : ∀ z i j, ι (z, i, j) → ℤˣ}
    (V : ∀ z i j, Space E (ι (z, i, j)) (sgn z i j))
    (κ : ∀ z i j, GInf E (sgn z i j) → ℂ)
    (ρ : ∀ z : Bool, R →+* A z)
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (A z))
    (down : ∀ z i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V z i (j + 1)).Form (κ z i (j + 1)) →ₗ[ℂ] (V z i j).Form (κ z i j))
    (right : ∀ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V z i j).Form (κ z i j) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j))
    (P : (V false 0 0).Form (κ false 0 0) →ₗ[ℂ] (V true 0 0).Form (κ true 0 0) →ₗ[ℂ] ℂ)
    (y : (V false 0 m).Form (κ false 0 m)) (φ : (V true 0 m).Form (κ true 0 m)) :
  (∑ S ∈ gridTuplesOn R ι (TwoGridPath.first m).edges, firstPointDatum ρ m reference S *
      P ((GridPath.column m.zero_le).formMap S false (V false) (κ false) (down false) (right false) y)
        ((GridPath.column m.zero_le).formMap S true (V true) (κ true) (down true) (right true) φ)) =
    ∑ Y : ∀ z (i : ↥(Ico 0 m)), Matrix (ι (z, 0, i.val + 1)) (ι (z, 0, i.val)) R,
      (∏ z : Bool, ∏ i : ↥(Ico 0 m), reducedPointDatum (ρ z) (reference z i.val) (Y z i)) *
        P (LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (false, 0, i))
              (F := fun i ↦ (V false 0 i).Form (κ false 0 i)) (down false 0) (Y false) y)
          (LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (true, 0, i))
              (F := fun i ↦ (V true 0 i).Form (κ true 0 i)) (down true 0) (Y true) φ) := by
  let e := firstPathMatricesEquiv (R := R) (ι := ι) m
  let weight (z : Bool) (i : ℕ) := reducedPointDatum (ρ z) (reference z i)
  let map (S : GridEdgeTuple R ι) (z : Bool) :=
    (GridPath.column m.zero_le).formMap S z (V z) (κ z) (down z) (right z)
  symm
  rw [← e.sum_comp]
  have h_summand (S : ↥(gridTuplesOn R ι (TwoGridPath.first m).edges)) :
      (∏ z : Bool, ∏ i : ↥(Ico 0 m), weight z i.val (e S z i)) *
        P (LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (false, 0, i))
            (F := fun i ↦ (V false 0 i).Form (κ false 0 i)) (fun i ↦ down false 0 i) (e S false) y)
          (LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (true, 0, i))
            (F := fun i ↦ (V true 0 i).Form (κ true 0 i)) (fun i ↦ down true 0 i) (e S true) φ) =
      firstPointDatum ρ m reference S.val * P (map S.val false y) (map S.val true φ) := by
    have h_map (z : Bool) : map S.val z =
        LinearMap.descendingChainWithMatrices (n := fun i ↦ ι (z, 0, i))
          (F := fun i ↦ (V z 0 i).Form (κ z 0 i)) (fun i ↦ down z 0 i) (e S z) :=
      GridPath.column_formMap_eq_descendingChainWithMatrices m.zero_le S.val z
        (V z) (κ z) (down z) (right z)
    rw [← h_map false, ← h_map true]
    have h_column (z : Bool) : (∏ i : ↥(Ico 0 m), weight z i.val (e S z i)) =
        columnPointDatum (ρ z) z 0 0 m (reference z) S.val :=
      Finset.prod_coe_sort _ (fun i ↦ weight z i (S.val (columnEdge z 0 i)))
    rw [Fintype.prod_bool, h_column true, h_column false]
    unfold firstPointDatum
    rw [mul_comm (columnPointDatum (ρ true) true 0 0 m (reference true) S.val)]
  calc
    _ = ∑ S : ↥(gridTuplesOn R ι (TwoGridPath.first m).edges),
        firstPointDatum ρ m reference S.val * P (map S.val false y) (map S.val true φ) :=
      Finset.sum_congr rfl fun S _ ↦ h_summand S
    _ = _ := Finset.sum_coe_sort (gridTuplesOn R ι (TwoGridPath.first m).edges)
      (fun S ↦ firstPointDatum ρ m reference S * P (map S false y) (map S true φ))

section ColumnChain

open Fintype Finset MatrixAlgebra

variable {E R R' : Type} [Field E] [CMType E]
  [CommRing R] [Fintype R] [CommRing R'] [Fintype R'] [DecidableEq R']
  {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
  {m b : ℕ} {z : Bool}

open Matrix in
/-- Averaging the point datum and comparing the two residue levels converts its
weighted period sum to the period with the first-path level factor. -/
lemma firstPointPeriod_mul_levelOrders_eq_firstPathPeriod
    (M₀ T₀ M : Modulus E) (T : Bool → Modulus E) (h : ∀ z, M.ideal ≤ (T z).ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor (h false)))
    (h_ratio : (card T₀.ResidueRing : ℂ) / card M₀.ResidueRing =
      card (T false).ResidueRing / (card M.ResidueRing : ℂ))
    (hm : 0 < m)
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    (V : ∀ z i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ z i j, GInf E (sign z i j) → ℂ)
    (σ : ι (false, 0, 0) ⊕ Unit ≃ ι (true, 0, 0))
    (χ : GridNode × GridNode → MulChar M.ResidueRing ℂ)
    (reference : ∀ z j, Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) (T z).ResidueRing)
    (down : ∀ z i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) M.ResidueRing →
      (V z i (j + 1)).Form (κ z i (j + 1)) →ₗ[ℂ] (V z i j).Form (κ z i j))
    (right : ∀ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) M.ResidueRing →
      (V z i j).Form (κ z i j) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j))
    (P : (V false 0 0).Form (κ false 0 0) →ₗ[ℂ] (V true 0 0).Form (κ true 0 0) →ₗ[ℂ] ℂ)
    (h_period : ∀ u y φ, P ((V false 0 0).formRep (κ false 0 0) u y)
      ((V true 0 0).formRep (κ true 0 0) (U.block σ (u, 1)) φ) = P y φ)
    (h_edge : ∀ z (g : GridNodeFamily M.ResidueRing ι) (S : GridEdgeTuple M.ResidueRing ι),
      ∀ b < m, ∀ (u : stdLevel E (ι (z, 0, b))) (v : stdLevel E (ι (z, 0, b + 1))),
      g (z, 0, b) = M.reductionGL u → g (z, 0, b + 1) = M.reductionGL v →
      ∀ x, (V z 0 b).formRep (κ z 0 b) u.val
        (down z 0 b (gridTupleAction g S (columnEdge z 0 b)) x) =
        gridEdgeCharProd χ g {columnEdge z 0 b} •
          down z 0 b (S (columnEdge z 0 b)) ((V z 0 (b + 1)).formRep (κ z 0 (b + 1)) v.val x))
    (y : (V false 0 m).Form (κ false 0 m)) (φ : (V true 0 m).Form (κ true 0 m)) :
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    let p : GridPath 0 m 0 0 := .column m.zero_le
    let map (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      gridPathFormMap (V z) (κ z) (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j))) p
    (∏ z : Bool, ∏ i ∈ Ico 0 m, (card (GL (ι (z, 0, i)) (T z).ResidueRing) : ℂ)) *
      (∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
        firstPointDatum ρ m reference S * P (map S false y) (map S true φ)) =
      firstPathLevelFactor T₀ M₀ m (fun i ↦ ι (false, 0, i)) *
        ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
          firstPathDatum m level (blockInlGL σ) χ (firstPointDatum ρ m reference) S *
            P (map S false y) (map S true φ) := by
  intro ρ level p map
  let : IsLocalHom (ρ false) := h_local
  have h_first : ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
      firstPathDatum m level (blockInlGL σ) χ (firstPointDatum ρ m reference) S *
        P (map S false y) (map S true φ) =
      card (FirstPathLevelCosets m level) * ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
        firstPointDatum ρ m reference S * P (map S false y) (map S true φ) := by
    refine sum_firstPathDatum_mul (ι := ι) m level (blockInlGL σ) χ (firstPointDatum ρ m reference)
      (fun S ↦ P (map S false y) (map S true φ)) ?_
    intro x S
    let g := x.family (blockInlGL σ)
    have h_end (z : Bool) : g (z, 0, m) = 1 := by
      simp [g, FirstPathLevelCosets.family, FirstPathLevelCosets.out, Nat.ne_of_gt hm]
    have h_diag : g (true, 0, 0) = blockInlGL σ (g (false, 0, 0)) := by
      simp [g, FirstPathLevelCosets.family]
    refine diagonalPeriodForm_tupleAction (ι := ι) (𝔪 := M) (m := m) (fun z ↦ V z 0 0)
      (fun z ↦ κ z 0 0) σ P h_period χ g h_diag S
      (fun z S ↦ match z with
        | false => map S false y
        | true => map S true φ) ?_
    intro z u hu
    have h_column (z : Bool) (F : (V z 0 m).Form (κ z 0 m))
        (u : stdLevel E (ι (z, 0, 0))) (hu : g (z, 0, 0) = M.reductionGL u) :=
      formRep_formMap_column_tupleAction (ι := ι) (𝔪 := M) (z := z) (m := m)
        (V z) (κ z) (down z) (right z) χ g (h_end z) S (h_edge z g S)
        m.zero_le F u hu (absurd · (Nat.ne_of_gt hm).symm)
    cases z
    · exact h_column false y u hu
    · exact h_column true φ u hu
  have h_level (i : ℕ) : card (GL (ι (false, 0, i)) (T false).ResidueRing) =
      triangleLevelFactor T₀ M₀ (ι (false, 0, i)) * (level false i).index :=
    card_GL_eq_triangleLevelFactor_mul_gridNodeResidueLevelIndex (ι := ι) (h true) (h false) h_local h_ratio i
  have h_true (i : ℕ) : (level true i).index = card (GL (ι (true, 0, i)) (T true).ResidueRing) := by
    dsimp only [level, ρ]
    rw [index_gridNodeResidueLevel_of_ne_firstColumn (ι := ι) (h true) (Or.inl rfl),
      Nat.card_eq_fintype_card]
  have h_card : (card (FirstPathLevelCosets m level) : ℂ) =
      ∏ i ∈ range m, ((level false i).index : ℂ) * card (GL (ι (true, 0, i)) (T true).ResidueRing) := by
    rw [card_firstPathLevelCosets_eq (ι := ι) (m := m) level, Nat.cast_prod]
    simp only [Nat.cast_mul, h_true]
  rw [h_first, h_card, Fintype.prod_bool, ← range_eq_Ico]
  simp only [firstPathLevelFactor, h_level, prod_mul_distrib, mul_assoc]
  ac_rfl

open Matrix in
/-- The diagonal period of two chains of point lifts is the period of the
first-path datum multiplied by the comparison factor of the residue levels. -/
lemma diagonalPeriodForm_transposedChain_eq
    (M₀ T₀ M : Modulus E) (T : Bool → Modulus E) (h : ∀ z, M.ideal ≤ (T z).ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor (h false)))
    (h_ratio : (card T₀.ResidueRing : ℂ) / card M₀.ResidueRing =
      card (T false).ResidueRing / (card M.ResidueRing : ℂ))
    (hm : 0 < m)
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    (V : ∀ z i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ z i j, GInf E (sign z i j) → ℂ)
    (σ : ι (false, 0, 0) ⊕ Unit ≃ ι (true, 0, 0))
    (χ : GridNode × GridNode → MulChar M.ResidueRing ℂ)
    (reference : ∀ z j, Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) (T z).ResidueRing)
    (down : ∀ z i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) M.ResidueRing →
      (V z i (j + 1)).Form (κ z i (j + 1)) →ₗ[ℂ] (V z i j).Form (κ z i j))
    (right : ∀ z i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) M.ResidueRing →
      (V z i j).Form (κ z i j) →ₗ[ℂ] (V z (i + 1) j).Form (κ z (i + 1) j))
    (P : (V false 0 0).Form (κ false 0 0) →ₗ[ℂ] (V true 0 0).Form (κ true 0 0) →ₗ[ℂ] ℂ)
    (h_period : ∀ u y φ, P ((V false 0 0).formRep (κ false 0 0) u y)
      ((V true 0 0).formRep (κ true 0 0) (U.block σ (u, 1)) φ) = P y φ)
    (h_edge : ∀ z (g : GridNodeFamily M.ResidueRing ι) (S : GridEdgeTuple M.ResidueRing ι),
      ∀ b < m, ∀ (u : stdLevel E (ι (z, 0, b))) (v : stdLevel E (ι (z, 0, b + 1))),
      g (z, 0, b) = M.reductionGL u → g (z, 0, b + 1) = M.reductionGL v →
      ∀ x, (V z 0 b).formRep (κ z 0 b) u.val
        (down z 0 b (gridTupleAction g S (columnEdge z 0 b)) x) =
        gridEdgeCharProd χ g {columnEdge z 0 b} •
          down z 0 b (S (columnEdge z 0 b)) ((V z 0 (b + 1)).formRep (κ z 0 (b + 1)) v.val x))
    (chain : ∀ z j, (V z 0 m).Form (κ z 0 m) →ₗ[ℂ] (V z 0 j).Form (κ z 0 j))
    (h_self : ∀ z, chain z m = LinearMap.id)
    (h_step : ∀ z j, j < m → chain z j =
      ((card (GL (ι (z, 0, j)) (T z).ResidueRing) : ℂ) •
        ∑ y, reducedPointDatum (Ideal.Quotient.factor (h z)) (reference z j) y • down z 0 j y).comp
          (chain z (j + 1)))
    (y : (V false 0 m).Form (κ false 0 m)) (φ : (V true 0 m).Form (κ true 0 m)) :
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    let p : GridPath 0 m 0 0 := .column m.zero_le
    let map (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      gridPathFormMap (V z) (κ z) (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j))) p
    P (chain false 0 y) (chain true 0 φ) =
      firstPathLevelFactor T₀ M₀ m (fun i ↦ ι (false, 0, i)) *
        ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
          firstPathDatum m level (blockInlGL σ) χ (firstPointDatum ρ m reference) S *
            P (map S false y) (map S true φ) := by
  intro ρ level p map
  let weight (z : Bool) (i : ℕ) := reducedPointDatum (ρ z) (reference z i)
  let c (z : Bool) (i : ℕ) : ℂ := card (GL (ι (z, 0, i)) (T z).ResidueRing)
  have h_chain (z : Bool) (i : ℕ) (hi : i ≤ m) :
      chain z i = LinearMap.descendingChain (F := fun j ↦ (V z 0 j).Form (κ z 0 j))
        (fun j ↦ c z j • ∑ Y, weight z j Y • down z 0 j Y) m i := by
    induction hi using Nat.decreasingInduction with
    | self => rw [h_self, LinearMap.descendingChain_self]
    | of_succ j hj ih => rw [h_step z j hj, LinearMap.descendingChain_of_lt _ hj, ← ih]
  rw [h_chain false 0 m.zero_le, h_chain true 0 m.zero_le,
    LinearMap.pairing_descending_weighted_matrix_sums (n := fun z i ↦ ι (z, 0, i))
      (F := fun z i ↦ (V z 0 i).Form (κ z 0 i)) m (fun z i ↦ down z 0 i) weight c P y φ,
    ← sum_firstPointDatum_eq_sum_descendingChainPairings m V κ ρ reference down right P y φ]
  exact firstPointPeriod_mul_levelOrders_eq_firstPathPeriod M₀ T₀ M T h h_local h_ratio hm
    V κ σ χ reference down right P h_period h_edge y φ

end ColumnChain

end ThetaLift

end
