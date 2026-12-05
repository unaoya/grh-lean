module

public import AutomorphicTheory.ThetaLift.Grid.ColumnPointMaps
public import AutomorphicTheory.ThetaLift.Grid.FirstPathData
public import AutomorphicTheory.ThetaLift.Grid.FirstPathPairing
public import AutomorphicTheory.ThetaLift.Weil.ReducedPointLift
public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors
public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.ResidueDeterminant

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
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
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
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis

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

namespace LinearMap

/-- A family of maps with the identity at its upper endpoint and the given
downward step at each lower endpoint is the decreasing composite of those steps. -/
lemma eq_decreasingInduction {M : ℕ → Type}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] {m b : ℕ}
    (step : ∀ i, M (i + 1) →ₗ[ℂ] M i) (chain : ∀ i, M m →ₗ[ℂ] M i)
    (h_self : chain m = LinearMap.id)
    (h_step : ∀ i < m, chain i = (step i).comp (chain (i + 1)))
    (hb : b ≤ m) :
    chain b = Nat.decreasingInduction (motive := fun i _ ↦ M m →ₗ[ℂ] M i)
      (fun i _ L ↦ (step i).comp L) LinearMap.id hb := by
  induction hb using Nat.decreasingInduction with
  | self => simpa only [Nat.decreasingInduction_self] using h_self
  | of_succ i hi ih =>
    rw [h_step i hi, Nat.decreasingInduction_succ_left (smn := hi), ← ih]

end LinearMap

open Fintype Finset in
/-- The common twisting factor cancels in the ratio of residue-ring orders for
two depths at the chosen places. -/
lemma AutomorphicForm.LevelPlaces.card_levelModulus_div_eq_chosenNorm_ofFamilyAndFinset
    {E I : Type} [Field E] [CMType E] [Fintype I]
    (w : I → FinPlace E) (Q : Finset (FinPlace E))
    (h : IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E))) (a b : ℕ) :
    let S := LevelPlaces.ofFamilyAndFinset w Q h
    (card (S.levelModulus a).ResidueRing : ℂ) / card (S.levelModulus b).ResidueRing =
      ((∏ i, (w i).q : ℕ) : ℂ) ^ a / ((∏ i, (w i).q : ℕ) : ℂ) ^ b := by
  dsimp only
  simp [card_levelModulus_ofFamilyAndFinset, mul_div_mul_right, prod_eq_zero_iff]

/-- Keeping the chosen places fixed makes the ratio of residue orders independent of the twist. -/
lemma AutomorphicForm.LevelPlaces.card_levelModulus_div_eq_of_same_chosen_places
    {E I : Type} [Field E] [CMType E] [Fintype I]
    (w : I → FinPlace E) {Q Q' : Finset (FinPlace E)}
    (h : IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E)))
    (h' : IsConjApart (Sum.elim w (Subtype.val : ↥Q' → FinPlace E)))
    (a b : ℕ) :
    let S := LevelPlaces.ofFamilyAndFinset w Q h
    let S' := LevelPlaces.ofFamilyAndFinset w Q' h'
    (Fintype.card (S.levelModulus a).ResidueRing : ℂ) / Fintype.card (S.levelModulus b).ResidueRing =
      (Fintype.card (S'.levelModulus a).ResidueRing : ℂ) / Fintype.card (S'.levelModulus b).ResidueRing := by
  exact (LevelPlaces.card_levelModulus_div_eq_chosenNorm_ofFamilyAndFinset w Q h a b).trans
    (LevelPlaces.card_levelModulus_div_eq_chosenNorm_ofFamilyAndFinset w Q' h' a b).symm

open Matrix in
/-- The lower triangle group order is the residue-level factor times the first-column index. -/
lemma ThetaLift.card_GL_eq_triangleLevelFactor_mul_gridNodeResidueLevelIndex
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {M M₀ T T₀ N : Modulus E}
    (h : M.ideal ≤ N.ideal) (hT : M.ideal ≤ T.ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor hT))
    (h_ratio : (Fintype.card T₀.ResidueRing : ℂ) / Fintype.card M₀.ResidueRing =
      (Fintype.card T.ResidueRing : ℂ) / Fintype.card M.ResidueRing)
    (i : ℕ) :
    (Fintype.card (GL (ι (false, 0, i)) T.ResidueRing) : ℂ) =
      triangleLevelFactor T₀ M₀ (ι (false, 0, i)) *
        gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (false, 0, i) := by
  rw [triangleLevelFactor, h_ratio, gridNodeResidueLevelIndex,
    index_gridNodeResidueLevel_firstColumn (ι := ι) h, Nat.card_eq_fintype_card]
  let : IsLocalHom (Ideal.Quotient.factor hT) := h_local
  exact MatrixAlgebra.card_generalLinearGroup_eq_of_surjective_localRingHom
    (n := ι (false, 0, i)) (Ideal.Quotient.factor hT) (Ideal.Quotient.factor_surjective _)

namespace ThetaLift

section ColumnChain

open Fintype Finset MatrixAlgebra

variable {E R R' : Type} [Field E] [CMType E]
  [CommRing R] [Fintype R] [CommRing R'] [Fintype R'] [DecidableEq R']
  {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
  {m b : ℕ} {z : Bool}

/-- The chain of reduced point lifts equals the product of the finite general
linear group orders times the sum of the matrix-weighted column maps. -/
lemma transposedChain_eq_sum {sign : ∀ i j, ι (z, i, j) → ℤˣ}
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
/-- Factoring the determinant characters on the second column through the
second residue modulus makes the first-path datum invariant at the specified
residue levels. The matrix bound controls the number of roots of unity. -/
lemma isGridPathDatum_firstPathDatum_of_det_char
    (M : Modulus E) (T : Bool → Modulus E) (h : ∀ z, M.ideal ≤ (T z).ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor (h false)))
    (diagonal : ∀ i, GL (ι (false, i, i)) M.ResidueRing →*
      GL (ι (true, i, i)) M.ResidueRing)
    (χ : GridNode × GridNode → MulChar M.ResidueRing ℂ)
    (ψ : ℕ → MulChar (T true).ResidueRing ℂ)
    (h_char : ∀ b i (g : stdLevel E (ι (true, 0, i))),
      χ (columnEdge true 0 b) (M.reductionGL g).val.det =
        ψ b ((T true).reductionGL g).val.det)
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (T z).ResidueRing)
    (lift : ∀ i, Matrix (ι (false, 0, i + 1)) (ι (false, 0, i)) M.ResidueRing)
    (h_lift : ∀ i < m, (lift i).map (Ideal.Quotient.factor (h false)) = reference false i ∧ HasLeftInv (lift i))
    (N : ℕ) (h_bound : ∀ p : Bool × Fin m,
      Fintype.card (Matrix (ι (p.1, 0, p.2)) (ι (p.1, 0, p.2)) M.ResidueRing) ≤ N) :
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    IsGridPathDatum (gridLevelAndDiagonalGroup m (fun z ↦ level z m) diagonal)
      χ (N ^ (2 * m)) (TwoGridPath.first m).edges
      (firstPathDatum m level (diagonal 0) χ (firstPointDatum ρ m reference)) := by
  intro ρ level
  let : IsLocalHom (ρ false) := h_local
  refine isGridPathDatum_firstPathDatum (ι := ι) m level diagonal χ ρ
    reference lift h_lift rfl ?_ ?_
  · intro k h_level U
    have h_action (z : Bool) (b i : ℕ) (hi : i ≤ m) :
        (k (z, 0, i)).map (ρ z) = 1 ∧ χ (columnEdge z 0 b) (k (z, 0, i)).val.det = 1 := by
      cases z
      · have hk : k (false, 0, i) = 1 := by
          simpa [level, gridNodeResidueLevel] using h_level false i hi
        simp [hk]
      have hk : (k (true, 0, i)).map (Ideal.Quotient.factor (h true)) = 1 :=
        gridNodeResidueLevel_le_ker (ι := ι) (ρ true) (true, 0, i) (h_level true i hi)
      refine ⟨hk, ?_⟩
      simpa [hk] using Modulus.det_char_eq_of_reductionGL (h true)
        (χ (columnEdge true 0 b)) (ψ b) (h_char b i) (k (true, 0, i))
    have h_red (z : Bool) (i : ℕ) (hi : i ≤ m) :
        (k (z, 0, i)).map (ρ z) = 1 :=
      (h_action z 0 i hi).1
    have h_prod : gridEdgeCharProd χ k (TwoGridPath.first m).edges = 1 := by
      refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨z, i, hi, rfl⟩ := TwoGridPath.mem_edges_first.1 he
      simp [(h_action z i i hi.le).2, (h_action z i (i + 1) hi).2]
    exact firstPointDatum_gridTupleAction ρ m reference χ k h_red h_prod U
  · exact card_firstPathLevelCosets_le (ι := ι) (m := m)
      (fun p ↦ level p.1 p.2) h_bound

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

open Matrix in
/-- The initial data are admissible when the two upper-column residue characters come from the same tame part. -/
lemma isGridPathDatum_firstPathDatum_of_tame_columns
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] {m : ℕ}
    (M : Modulus E) (T : Bool → Modulus E) (h : ∀ z, M.ideal ≤ (T z).ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor (h false)))
    (diagonal : ∀ i, GL (ι (false, i, i)) M.ResidueRing →*
      GL (ι (true, i, i)) M.ResidueRing)
    (base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    {chosen : Set (FinPlace E)} (h_base : ∀ w ∉ chosen, base w = 1)
    (h_M : chosen ⊆ M.places) (h_T : chosen ⊆ (T true).places)
    {a : ℕ → AutChar E} {weight : ℕ → NumberField.InfinitePlace E → ℤ}
    (h_weight : ∀ b, (a b).HasWeight (weight b) (gridLiftTamePart base twist false b))
    (reference : ∀ z i, Matrix (ι (z, 0, i + 1)) (ι (z, 0, i)) (T z).ResidueRing)
    (lift : ∀ i, Matrix (ι (false, 0, i + 1)) (ι (false, 0, i)) M.ResidueRing)
    (h_lift : ∀ i < m, (lift i).map (Ideal.Quotient.factor (h false)) = reference false i ∧ HasLeftInv (lift i))
    (N : ℕ) (h_bound : ∀ p : Bool × Fin m,
      Fintype.card (Matrix (ι (p.1, 0, p.2)) (ι (p.1, 0, p.2)) M.ResidueRing) ≤ N) :
    let χ := gridEdgeResidueCharacter M (gridLiftTamePart base twist)
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    IsGridPathDatum (gridLevelAndDiagonalGroup m (fun z ↦ level z m) diagonal)
      χ (N ^ (2 * m)) (TwoGridPath.first m).edges
      (firstPathDatum m level (diagonal 0) χ (firstPointDatum ρ m reference)) := by
  intro χ
  refine isGridPathDatum_firstPathDatum_of_det_char (ι := ι) M T h h_local diagonal χ
    (fun b ↦ (T true).charOfTamePart (gridLiftTamePart base twist false b))
    ?_ reference lift h_lift N h_bound
  intro b i g
  have h_det (S : Modulus E) (hS : chosen ⊆ S.places) :
      (a b).val (G.det (s := (1 : ι (true, 0, i) → ℤˣ)) (1, g.val)) =
        S.charOfTamePart (gridLiftTamePart base twist false b) (S.reductionGL g).val.det := by
    refine (h_weight b).apply_det_eq_charOfTamePart (fun w hw ↦ ?_) g
    simp [gridLiftTamePart, h_base w (fun hw' ↦ hw (hS hw'))]
  simpa [χ, gridEdgeResidueCharacter, IsGridVerticalEdge] using
    (h_det M h_M).symm.trans (h_det (T true) h_T)

end ThetaLift

end
