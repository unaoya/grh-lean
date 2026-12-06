module

public import AutomorphicTheory.ThetaLift.Grid.ColumnPointMaps
public import AutomorphicTheory.ThetaLift.Grid.FirstPathData
public import AutomorphicTheory.ThetaLift.Grid.FirstPathPairing
public import AutomorphicTheory.ThetaLift.Weil.ReducedPointLift
public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors
public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.ResidueDeterminant

public import KeyTheorems.ChainVolume.AuxiliaryForms.FirstColumnDiagonalPeriods
public import Representations.FiniteGL.FiniteRingCounts
public import MainProof.Data.GridPathData
public import KeyTheorems.ChainVolume.Chain.Moduli
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant
public import MainProof.Data.ComparisonData
public import MainProof.Data.ExchangeModuli
public import Representations.DiscreteSeries.YoungDiagram.Indices.LabelsAndIndexTypes
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import MainProof.Data.TargetParameter
public import MainProof.Data.TwistLevelPlaces
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import MainProof.Data.PrincipalForms
public import MainProof.Data.RowLiftData
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import MainProof.Data.RowIndices
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import MainProof.Data.ColumnLiftData
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import New.Setting.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.Setting.Sizes.ScaleAndTowerBounds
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
public import New.LowerBound.SpanningAuxiliaryForms.Parameters
public import MainProof.Data.LiftTowerGrading
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import KeyTheorems.ChainVolume.AuxiliaryForms.GridLevelFactors
public import KeyTheorems.ChainVolume.AuxiliaryForms.FirstPathAdmissibility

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

namespace ThetaLift

section ColumnChain

open Fintype Finset MatrixAlgebra

variable {E R R' : Type} [Field E] [CMType E]
  [CommRing R] [Fintype R] [CommRing R'] [Fintype R'] [DecidableEq R']
  {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
  {m b : ℕ} {z : Bool}

/-- The chain of reduced point lifts equals the product of the finite general
linear group orders times the sum of the matrix-weighted column maps. -/
private lemma transposedChain_eq_sum {sign : ∀ i j, ι (z, i, j) → ℤˣ}
    (ρ : R →+* R') (reference : ∀ j, Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) R')
    (V : ∀ i j, Space E (ι (z, i, j)) (sign i j))
    (κ : ∀ i j, GInf E (sign i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V i (j + 1)).Form (κ i (j + 1)) →ₗ[ℂ] (V i j).Form (κ i j))
    (right : GridEdgeTuple R ι → ∀ i j,
      (V i j).Form (κ i j) →ₗ[ℂ] (V (i + 1) j).Form (κ (i + 1) j))
    (chain : ∀ j, (V 0 m).Form (κ 0 m) →ₗ[ℂ] (V 0 j).Form (κ 0 j))
    (h_self : chain m = LinearMap.id)
    (h_step : ∀ j < m, chain j =
      ((Fintype.card (GL (ι (z, 0, j)) R') : ℂ) •
        ∑ y, reducedPointDatum ρ (reference j) y • down 0 j y).comp (chain (j + 1)))
    (hb : b ≤ m) :
    chain b = (∏ j ∈ Ico b m, (Fintype.card (GL (ι (z, 0, j)) R') : ℂ)) •
        ∑ S ∈ gridTuplesOn R ι ((GridPath.column hb).edges z),
          columnPointDatum ρ z 0 b m reference S •
            gridPathFormMap V κ (fun i j ↦ down i j (S (columnEdge z i j))) (right S) (GridPath.column hb) := by
  induction hb using Nat.decreasingInduction with
  | self =>
    simp [h_self, GridPath.column_self, GridPath.edges, gridPathFormMap,
      gridTuplesOn_empty, columnPointDatum]
  | of_succ j hj ih =>
    have h_new : columnEdge z 0 j ∉ (GridPath.column hj).edges z := by
      simp [GridPath.edges_column]
    let tail (S : GridEdgeTuple R ι) :=
      gridPathFormMap V κ (fun a i ↦ down a i (S (columnEdge z a i))) (right S) (GridPath.column hj)
    have h_tail (S : GridEdgeTuple R ι) (y : Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) R) :
        tail (Function.update S (columnEdge z 0 j) y) = tail S := by
      refine gridPathFormMap_congr (z := z) V κ
        (fun a i ↦ down a i (Function.update S (columnEdge z 0 j) y (columnEdge z a i)))
        (right (Function.update S (columnEdge z 0 j) y))
        (downMap' := fun a i ↦ down a i (S (columnEdge z a i))) (rightMap' := right S)
        (GridPath.column hj) ?_ ?_
      · intro i i' he
        have h_ne : columnEdge z i i' ≠ columnEdge z 0 j := fun h ↦ h_new (h ▸ he)
        rw [Function.update_of_ne h_ne]
      · intro i i' he
        rw [GridPath.edges_column] at he
        obtain ⟨k, _, hk⟩ := mem_image.mp he
        have h_impossible : 0 = i + 1 := congrArg (fun e : GridNode × GridNode ↦ e.2.2.1) hk
        omega
    rw [h_step j hj, ih, LinearMap.smul_comp, LinearMap.comp_smul, prod_eq_prod_Ico_succ_bot hj, smul_smul]
    congr 1
    simpa only [tail, GridPath.column_of_lt hj, GridPath.edges, gridPathFormMap] using
      sum_columnPointDatum_comp ρ reference hj h_new (down 0 j) tail h_tail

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
  have h_pairing : P (chain false 0 y) (chain true 0 φ) =
      (∏ i ∈ range m, (card (GL (ι (false, 0, i)) (T false).ResidueRing) : ℂ) *
        card (GL (ι (true, 0, i)) (T true).ResidueRing)) *
      ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.first m).edges,
        firstPointDatum ρ m reference S * P (map S false y) (map S true φ) := by
    have h_map (z : Bool) {S S' : GridEdgeTuple M.ResidueRing ι}
        (h_eq : ∀ e ∈ p.edges z, S e = S' e) : map S z = map S' z :=
      gridPathFormMap_congr (z := z) (V z) (κ z)
        (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j)))
        (downMap' := fun i j ↦ down z i j (S' (columnEdge z i j)))
        (rightMap' := fun i j ↦ right z i j (S' (rowEdge z i j))) p
        (fun i j he ↦ congrArg (down z i j) (h_eq _ he))
        (fun i j he ↦ congrArg (right z i j) (h_eq _ he))
    have h_sum := sum_firstPointDatum_pairing (ι := ι) ρ m reference P
      (fun S ↦ map S false) (fun S ↦ map S true) (h_map false) (h_map true) y φ
    have h_chain (z : Bool) := transposedChain_eq_sum (ι := ι) (z := z) (m := m)
      (ρ z) (reference z) (V z) (κ z) (down z) (fun S i j ↦ right z i j (S (rowEdge z i j)))
      (chain z) (h_self z) (h_step z) m.zero_le
    rw [h_sum, h_chain false, h_chain true, range_eq_Ico]
    simp only [prod_mul_distrib, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_assoc]
    ac_rfl
  rw [h_first, h_card, h_pairing]
  simp only [firstPathLevelFactor, h_level, prod_mul_distrib, mul_assoc]

end ColumnChain

end ThetaLift

end
