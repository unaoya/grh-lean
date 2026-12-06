module

public import MainProof.Data.GridPathData
public import AutomorphicTheory.ThetaLift.Weil.OppositeSpaceLifts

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

/-- The kernels at infinity of the node `(i, n)` of the triangle: that of the parameter `gridParam`
for `b = false`, and that of its negative for `b = true`.
The abbreviation specializes `kernelPair` to the node. Its value at `false` reduces to the type
kernel of `TriangleForm`, and both values can be used directly in the hypotheses of `IsEdgeFamily`. -/
abbrev triangleKernel (b : Bool) : GInf D.E (D.gridSigns z i 0 n) → ℂ :=
  kernelPair (D.gridParam z i 0 n) (D.gridSigns z i 0 n) b

/-- The character of the left pairs that add the block `i + 1`, on a space with index type `M`: the
inverse of the character `gridChar ϑ (!z) (0 + i)` of the first lift `triangleLift z ϑ i 0` of row
`i`, times `upsilonU1` (the splitting character on the norm-one ideles) to the rank of the space. -/
abbrev leftPairChar (M : Type) [Fintype M] : AutChar D.E :=
  oppositeChar (D.gridChar ϑ (!z) (0 + i)) M

/-- Polynomial data at infinity for an edge from a node in column `n` to a node in column `n'`. -/
abbrev EdgePoly (n' : ℕ) : Type :=
  MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z 0 n' × D.GridIndex z 0 n) ℂ

/-- The polynomial `Φ` makes an edge (`IsEdgeFamily`) along the left pair, from the node
`(i + 1, n)` to the node `(i, n + 1)`, with the characters `leftPairChar` of row `i`. -/
abbrev IsLeftPair (Φ : D.EdgePoly z n (n + 1)) : Prop :=
  IsEdgeFamily (fun ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) ↦ D.leftPairChar z ϑ i) (D.triangleKernel z (i + 1) n)
    (D.triangleKernel z i (n + 1)) true Φ

/-- The polynomial `Φ` makes an edge along the reversed pair, from the node `(i, n + 1)` to the
node `(i + 1, n)`, each space with its character in `IsLeftPair`. -/
abbrev IsReversedPair (Φ : D.EdgePoly z (n + 1) n) : Prop :=
  IsEdgeFamily (fun ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) ↦ D.leftPairChar z ϑ i) (D.triangleKernel z i (n + 1))
    (D.triangleKernel z (i + 1) n) true Φ

/-- The joint harmonic from `(i + 1, n)` to `(i, n + 1)` uses the negatives of the
two grid parameters in that order and the weights of the opposite character. -/
noncomputable def leftTrianglePair (i n : ℕ) : D.EdgePoly z n (n + 1) :=
  jointHarmonic
    (fun τ : D.Φ ↦ card (D.GridIndex z 0 n) - D.gridWeight (!z) i (D.GridIndex z 0 n) τ)
    (fun τ : D.Φ ↦ card (D.GridIndex z 0 (n + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (n + 1)) τ)
    (-D.gridParam z (i + 1) 0 n) (-D.gridParam z i 0 (n + 1))
    (D.gridSigns z (i + 1) 0 n) (D.gridSigns z i 0 (n + 1))

/-- The joint harmonic from `(i, n + 1)` to `(i + 1, n)` uses the negatives of the
grid parameters in the reversed order, with the corresponding opposite weights. -/
noncomputable def reversedTrianglePair (i n : ℕ) : D.EdgePoly z (n + 1) n :=
  jointHarmonic
    (fun τ : D.Φ ↦ card (D.GridIndex z 0 (n + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (n + 1)) τ)
    (fun τ : D.Φ ↦ card (D.GridIndex z 0 n) - D.gridWeight (!z) i (D.GridIndex z 0 n) τ)
    (-D.gridParam z i 0 (n + 1)) (-D.gridParam z (i + 1) 0 n)
    (D.gridSigns z i 0 (n + 1)) (D.gridSigns z (i + 1) 0 n)

end AdmissibleData

end

end TriangleArrows

end
