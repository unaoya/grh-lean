module

public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import AutomorphicTheory.Weil.DualPair.Flip
public import AutomorphicTheory.ThetaLift.Grid.Paths
public import AutomorphicTheory.ThetaLift.Grid.GridSpaces
public import AutomorphicTheory.ThetaLift.PathPeriods.GridFormMaps
public import AutomorphicTheory.ThetaLift.Grid.GridEdgeData
public import AutomorphicTheory.ThetaLift.Grid.SupportedGridTuples
public import AutomorphicTheory.ThetaLift.Grid.PathData
public import AutomorphicTheory.ThetaLift.Grid.EdgeCharacters
public import AutomorphicTheory.ThetaLift.PathPeriods.GridPeriodTransfer
public import KeyTheorems.Exchange.Squares.SquareLaw
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleData
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.ChosenPlaces
public import Representations.DiscreteSeries.YoungDiagram.Indices.LabelsAndIndexTypes
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.HermitianSpaces
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import MainProof.Data.Sizes.Scales
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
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
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import MainProof.Data.Defs
public import MainProof.Data.GridNodes
public import MainProof.LowerBound.SpanningAuxiliaryForms.GridNodes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.GridPathData

/-! # GridPathData -/

section GridPathData

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

section GridModuli

open Ideal Quotient

variable {P : Parameters} {D : AdmissibleData P} (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m))

/-- The nonzero generator defines a principal level. -/
instance gridLevelGen_fact_ne_zero : Fact (D.gridLevelGen ≠ 0) :=
  ⟨pow_ne_zero _ D.piM_ne_zero⟩

/-- `(gridModulus ϑ).ideal ≤ (triangleModulus z ϑ).ideal` for either grid. -/
lemma gridModulus_ideal_le_triangleModulus_ideal (z : Bool) :
    (gridModulus ϑ).ideal ≤ (triangleModulus z ϑ).ideal :=
  ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ϑ.toTameChar)
    (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus z ϑ) rfl rfl z

/-- Reduction from the residue ring of `AdmissibleData.gridModulus` = ϖ^b Q to that of
`AdmissibleData.triangleModulus`, which is ϖQ for z false and ϖ^b for z true, with b = `D.natB`. -/
abbrev reduceToTriangle (z : Bool) :
    NumberField.RingOfIntegers D.E ⧸ (gridModulus ϑ).ideal →+*
      NumberField.RingOfIntegers D.E ⧸ (triangleModulus z ϑ).ideal :=
  factor (gridModulus_ideal_le_triangleModulus_ideal ϑ z)

end GridModuli

section GridDefs

open Matrix Fintype Exchange Space

variable {P : Parameters} {D : AdmissibleData P} (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) {z : Bool} {i j a b : ℕ} (c : Bool)
  (l : ℕ) (n : Type) [Fintype n]

/-- The forms of the kernel at a node for the parameter `-gridParam`:
conjugate forms in grid `Y`, and forms in grid `Ỹ`, whose `gridParam` carries the opposite sign. -/
abbrev GridForm (z : Bool) (a b : ℕ) : Type :=
  (D.gridSpace 0 z a b).Form (kernelPair (D.gridParam z 0 a b) (D.gridSigns z 0 a b) true)

/-- The index set at `(z, a, b)` is `D.GridIndex z a b`. -/
abbrev NodeIndex (p : GridNode) : Type := D.GridIndex p.1 p.2.1 p.2.2

/-- The forms of level `𝔟`, the principal level of `AdmissibleData.gridLevelGen`, at the node
`(true, 0, i)`, the space `Ỹ^i_0`. For `i = m` these are the forms at the start of every path. -/
abbrev GridLevelForm (i : ℕ) : Submodule ℂ (D.GridForm true 0 i) :=
  (D.gridSpace 0 true 0 i).levelFormSubmodule (kernelPair (D.gridParam true 0 0 i) (D.gridSigns true 0 0 i) true)
    (principalLevel (D.GridIndex true 0 i) D.gridLevelGen)

/-- At a node with i, j ≤ m the two types of its `ThetaLift.Exchange.kernelPair` are cuspidal and
complex conjugates of each other. -/
lemma isConjKernelPair_gridKernel (h_le : i ≤ D.m ∧ j ≤ D.m) :
    IsConjKernelPair (kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j)) := by
  refine ThetaLift.isConjKernelPair_kernelPair_gridParamAt
    (z := z) (i := i) (j := j) (halfGap := D.halfGap) D.basisNumber D.weight
    D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (fun τ ↦ (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 τ)) ?_
  have h_rank : card (GridNodeIndex D.RowIndex D.t z i j) ≤ 2 * D.n D.m :=
    card_gridNodeIndex_le_two_mul_columnStageRank z
      (by simpa only [D.card_rowIndex] using D.r_add_one) h_le.1 h_le.2
  simp only [gapThreshold, Nat.add_zero]
  exact (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left h_rank 3)).trans
    (D.nat_le_of_hasLogBound : 500 * (2 * D.n D.m) ^ 3 ≤ D.gap)

/-- The transposed lift, from forms at `(0, b + 1)` to forms at `(0, b)` of grid z, with the datum
`Exchange.pointDatum` (the indicator of the inclusion matrix), times the cardinality
`triangleGLCard z ϑ b`. -/
abbrev pointTransposedLift (z : Bool) (b : ℕ) : D.GridForm z 0 (b + 1) →ₗ[ℂ] D.GridForm z 0 b :=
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
abbrev transposedMove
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
abbrev liftMove
    (y : Matrix (D.GridIndex z (a + 1) b) (D.GridIndex z a b) (gridModulus ϑ).ResidueRing) :
    D.GridForm z a b →ₗ[ℂ] D.GridForm z (a + 1) b :=
  modLift (D.gridSpace 0 z a b) (D.gridSpace 0 z (a + 1) b) (gridChar ϑ z a)
    (D.gridHarmonic 0 true z a z a b (a + 1) b)
    (Pi.single y 1)
    (kernelPair (D.gridParam z 0 a b) (D.gridSigns z 0 a b) true)
    (kernelPair (D.gridParam z 0 (a + 1) b) (D.gridSigns z 0 (a + 1) b) true)

end GridDefs

end AdmissibleData

section

open ThetaLift.Exchange Space

variable {P : Parameters} {D : AdmissibleData P}

namespace AdmissibleData

/-- The period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j` along `U(Y^j_j) → U(Ỹ^j_j)`. The
second form is translated by a real point `g` of `U(Ỹ^j_j)` and, on the added line, by the `j`-th
power of `NumberFields.Modulus.flipScalar`, the finite idele `ū / u` with `u` a fixed multiple of the chosen
idele generating `𝔪 = gridModulus ϑ`. -/
abbrev diagonalPeriodForm (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) {j : ℕ} (h : j ≤ D.m)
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
abbrev gridPeriod (Γ : TwoGridPath D.m) (Ψ : ∀ ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m), ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ)
    (g : GInf D.E (D.gridSigns true 0 Γ.diagonalIndex Γ.diagonalIndex)) (x : D.PeriodTriple) : ℂ :=
  Γ.periodSum (Ψ x.1) (diagonalPeriodForm x.1 Γ.diagonalIndex_le g)
    (fun S ↦ (Γ.half false).formMap S false (D.gridSpace 0 false)
      (fun a i ↦ kernelPair (D.gridParam false 0 a i) (D.gridSigns false 0 a i) true)
      (fun a i ↦ transposedMove (D := D) (ϑ := x.1) (z := false) (a := a) (b := i))
      (fun a i ↦ liftMove (D := D) (ϑ := x.1) (z := false) (a := a) (b := i)) x.2.1)
    (fun S ↦ (Γ.half true).formMap S true (D.gridSpace 0 true)
      (fun a i ↦ kernelPair (D.gridParam true 0 a i) (D.gridSigns true 0 a i) true)
      (fun a i ↦ transposedMove (D := D) (ϑ := x.1) (z := true) (a := a) (b := i))
      (fun a i ↦ liftMove (D := D) (ϑ := x.1) (z := true) (a := a) (b := i)) x.2.2)

end AdmissibleData

end

end
end

end GridPathData
