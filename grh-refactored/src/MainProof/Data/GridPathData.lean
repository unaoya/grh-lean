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
public import MainProof.Data.Sizes.LevelPrimes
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
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Weights

/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = AdmissibleData.piM`, of norm `M`, generates the product of the chosen
places, and `Q` denotes the ideal product over the twist places `ϑ.Q`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Notation

| Role | Notation |
| --- | --- |
| Full grid modulus, triangle modulus, arbitrary modulus | `M` (or `M ϑ`), `T z`, `𝔪` |
| Norm of the product of chosen places | `D.M` |
| Weight at an infinite place and column counts | `weight v`, `κ v h` |
| Base lift character and level character | `χ₀`, `χ` |
| Full gap and half gap | `gap = 2 * halfGap` |
| Set of permitted places, chosen family, twist places | `allowed`, `chosen`, `ϑ.Q` |
| Residue character at a finite place | `ω w` |
| Sign of the added line and diagonal equivalence | `line`, `diagonal` |

## Main definitions and results

* `AdmissibleData.gridModulus`: the modulus `M ϑ = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`AdmissibleData.gridModulus_one_ideal`).
* `AdmissibleData.liftMove`, `AdmissibleData.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `ThetaLift.IsGridPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `AdmissibleData.gridPeriod`, `ThetaLift.GridPeriodProportionalTo`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `NumberFields.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `AdmissibleData.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `AdmissibleData.GridIndex`, `AdmissibleData.gridSigns`, `AdmissibleData.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `ThetaLift.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

/-!
## The moduli and levels of the grids

* `AdmissibleData.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus by the two triangle ideal inclusions.
-/

section GridModuli

open Ideal Quotient

variable {P : Parameters} {D : AdmissibleData P} (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m))

/-- `D.natB` is nonzero. -/
instance instNeZeroNatB : NeZero D.natB := .of_pos D.nat_le_of_hasLogBound

/-- The element `ϖ ^ D.natB` of the ring of integers of `E`, with `ϖ = D.piM` the generator of
the product of the chosen places. -/
abbrev gridLevelGen : NumberField.RingOfIntegers D.E := D.piM ^ D.natB


/-- The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power
`D.natB`, times the product of the places of `ϑ`. -/
abbrev gridModulus : Modulus D.E := (D.levelPlaces ϑ.toTameChar).levelModulus D.natB

/-- `(D.gridModulus 1).ideal = span {D.gridLevelGen}` since the trivial twist has no places. -/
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

/-- The twist whose places divide `AdmissibleData.triangleModulus`: `ϑ` in the grid `false`, the trivial
twist in the grid `true`. -/
abbrev triangleTwist (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : Bool → (ClassField.MFoldTwist D.E (D.M * D.N) D.m) := fun z ↦ z.rec ϑ 1

variable (D) in
/-- The exponent of the chosen places in `AdmissibleData.triangleModulus`: `1` in the grid `false`,
`D.natB` in the grid `true`. -/
abbrev triangleExponent : Bool → ℕ := fun z ↦ z.rec 1 D.natB

/-- The exponent `D.triangleExponent z` is nonzero in both grids. -/
instance instNeZeroTriangleExponent (z : Bool) : NeZero (D.triangleExponent z) := by
  cases z <;> infer_instance

/-- The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the
transposed lifts `AdmissibleData.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of
the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.natB` if `z` is true. Here `ϖ = D.piM`. -/
abbrev triangleModulus (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : Modulus D.E :=
  (D.levelPlaces (triangleTwist ϑ z).toTameChar).levelModulus (D.triangleExponent z)



end GridModuli

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

section GridDefs

open Matrix Fintype Exchange Space

variable {P : Parameters} {D : AdmissibleData P} (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) {z : Bool} {i j a b : ℕ} (c : Bool)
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


/-- The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. Write
`μ = D.untwistedLiftChar (l + 1)`, so that `D.liftChar ξ (l + 1) = μ ξ` for a tame character `ξ`,
and `υ = WeilData.upsilonU1` for the splitting character restricted to the norm-one ideles. For a
vertical edge (`c = true`) the character is `μ ϑ ^ (l + 1) υ ^ ⌊card n / 2⌋`. For a horizontal edge
(`c = false`) it is `μ υ ^ ⌈card n / 2⌉`, without twist. -/
abbrev gridChar : AutChar D.E :=
  ThetaLift.gridLiftChar D.chiZero D.chiM D.gap ϑ.toTameChar c l (card n)

/-- The order of the general linear group of the node `(0, n)` modulo `triangleModulus z ϑ`. -/
abbrev triangleGLCard (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (n : ℕ) : ℕ :=
  ThetaLift.Exchange.gridTriangleGLCard (A := D.RowIndex) (t := D.t) z (D.triangleModulus z ϑ) n



/-! ### Edges and identifications of spaces -/


/-- The character `AdmissibleData.gridChar` has weight `D.gridWeight c l n`, which is the exponent of `υ`
in it (`⌊card n / 2⌋` or `⌈card n / 2⌉`) minus `D.liftWeight (l + 1)`. Its tame part
`ThetaLift.gridLiftTamePart` is the family of residue characters `ω ^ (l + 1)`, `ω = D.chiMLocal`, times
the tame part of `ϑ ^ (l + 1)` if `c` is true. -/
instance gridChar_hasWeight :
    (gridChar ϑ c l n).HasWeight (D.gridWeight c l n) (gridLiftTamePart D.chiMLocal ϑ.tamePart c l) := by
  have h_weight : (fun τ : D.Φ ↦ gridWeightAt c (card n)
      (D.liftWeight 0 τ + (l + 1) * D.gap)) = D.gridWeight c l n := by
    funext τ
    rw [← D.liftWeight_add 0, Nat.zero_add, AdmissibleData.gridWeight, gridWeightAt]
  rw [← h_weight]
  exact gridLiftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap ϑ.toTameChar c l (card n)

/-! ### Transposed lifts and lifts -/


variable {ϑ}



end GridDefs

end AdmissibleData

section

open ThetaLift.Exchange Space

variable {P : Parameters} {D : AdmissibleData P}

namespace AdmissibleData




end AdmissibleData

end

end
