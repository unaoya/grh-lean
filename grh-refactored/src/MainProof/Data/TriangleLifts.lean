module

public import MainProof.Data.GridPathData
public import AutomorphicTheory.ThetaLift.Weil.OppositeSpaceLifts
public import MainProof.Data.Defs

/-!
# The lifts and transposed lifts along the triangle

The joint harmonics for the left and reversed pairs give the maps between `(i, n + 1)` and
`(i + 1, n)`.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open Exchange

open PoincareMap

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

section

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

namespace AdmissibleData

-- The index type of the node `(i, n + 1)` unfolds to a sum type, and `kernelPair l s false` to
-- `typeKernel l s`; rewriting below has to see through both.
attribute [local implicit_reducible] AdmissibleData.GridIndex BlockIndex kernelPair

/-! ### Left and reversed pairs, descents and ascents -/

variable {P : Parameters} (D : AdmissibleData P) (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (i n : ℕ)

/-- The character of the left pairs that add the block `i + 1`, on a space with index type `M`: the
inverse of the character `gridChar ϑ (!z) (0 + i)` of the first lift `triangleLift z ϑ i 0` of row
`i`, times `upsilonU1` (the splitting character on the norm-one ideles) to the rank of the space. -/
abbrev leftPairChar (M : Type) [Fintype M] : AutChar D.E :=
  oppositeChar (D.gridChar ϑ (!z) (0 + i)) M

end AdmissibleData

end

end TriangleArrows

end
