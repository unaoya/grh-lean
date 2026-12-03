module

public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import New.LowerBound.ComparisonGeometry.ComparisonData

/-!
# Coordinate data for the first-factor series

The choice of a class and rows determines the constant rows of the determinant product
and hence its coordinates in the Weyl basis. The finite datum and the theta series use
those coordinates at the added definite space.

## Main definitions

* `New.Data.constantRows` gives the constant rows of each determinant.
* `New.Data.stackedDetProdCoords` gives the Weyl coordinates of their product.
* `New.Data.addedDatum` and `New.Data.leftSideSeries` give the datum and the series.

## Relation to the literature

Source: undetermined.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

section LineDefs

open Matrix Rows WeilData Fintype U Sum Equiv

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : D.LiftIndex)

/-- The chosen representative h♭ in U(W♭)(𝔸_f) of the class in `i`. -/
abbrev RowChoice.classRep (i : D.RowChoice) : Gf D.E D.FlatIndex := i.1.out

/-- The row indices chosen in `i`: `i.rows τ k` is the k-th list of 2m rows at the place τ. -/
abbrev RowChoice.rows (i : D.RowChoice) :
    D.Φ → Fin D.reducedHalfGap → Fin (2 * D.m) → D.FlatIndex := i.2

/-- The matrix Λ modulo ϖ² of the choice `i`. -/
abbrev ChoiceIndex.matrix {j : D.LiftIndex} (i : ChoiceIndex j) :
    Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing := i.1

/-- The class h♭ and the rows of the choice `i`. -/
abbrev ChoiceIndex.rowChoice {j : D.LiftIndex} (i : ChoiceIndex j) : D.RowChoice := i.2

/-- The index set of the definite space W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m}, with W♭ = E^{6m+1}. -/
abbrev AddedIndex : Type := Fin (2 * D.m + (D.m - j)) ⊕ D.FlatIndex ⊕ D.CarrierIndex

/-- The two groupings of the summands of W: as W_j ⊕ (E^j)⁻ ⊕ W^add, and as E^{3m} ⊕ W′, where
E^{3m} is on `D.CarrierIndex` and W′ = W_j ⊕ (E^j)⁻ ⊕ E^{3m−j} ⊕ W♭ is on `D.FirstFactorIndex j`. -/
def regroupEquiv : D.RowIndex ⊕ Fin j ⊕ AddedIndex j ≃ D.CarrierIndex ⊕ FirstFactorIndex j :=
  -- the inverse moves `D.CarrierIndex` to the end and reassociates
  ((sumComm ..).trans ((sumAssoc ..).trans
    ((sumAssoc ..).trans (sumCongr (Equiv.refl D.RowIndex) (sumAssoc ..))))).symm

/-- A bijection, chosen from equality of cardinalities, from 2m indices together with those of V″
to `D.posRank j = k + j − 1` indices together with those of W^add. -/
def posEquiv : Fin (2 * D.m) ⊕ FirstFactorIndex j ≃ Fin (D.posRank j) ⊕ AddedIndex j :=
  equivOfCardEq <| by
    -- `↓` counts `D.RowIndex` as a whole; what is left is `D.r + j = D.posRank j + D.m`
    simp [↓card_rowIndex]
    grind

/-- The column supporting a constant unit row of a determinant of height `h`. When
`h + a` lies past the positive indices of W_j, row `a` instead uses its column on E^{3m−j}. -/
def constantRowUnitColumn (h : Fin (D.posRank j)) (a : Fin (2 * D.m)) :
    Fin (D.posRank j) ⊕ AddedIndex j :=
  if ha : (h + a : ℕ) < D.posRank j then Sum.inl ⟨h + a, ha⟩
  else inr (Sum.inl (a.castAdd (D.m - j)))

/-- The constant rows: a matrix 𝖼 with 2m rows for each column of μ⁺ at the place τ
(`DetIndex j τ`). Its columns are the r₊ = `D.posRank j` positive indices of W_j and the indices of
W^add. For a column of height h < r₊, row a is the basis vector of W_j at the positive index h + a
if h + a < r₊, and the basis vector number a of E^{3m−j} otherwise. For the l-th column of height
r₊, the rows are the rows `i.rows τ l` of τ(Y), placed in the columns of W♭. -/
def constantRows (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (τ : NumberField.InfinitePlace D.E) :
    DetIndex j τ → Matrix (Fin (2 * D.m)) (Fin (D.posRank j) ⊕ AddedIndex j) ℂ :=
  (fun h ↦ (inclMatrix ℂ (constantRowUnitColumn j h.1))ᵀ) ⊕ᵥ
    fun k : Fin D.reducedHalfGap ↦
      fromCols 0 (fromCols 0 (fromCols ((Y.map (Φ τ)).submatrix (i.rows τ k) id) 0))

/-- At a height below the positive rank, each constant row is a unit row at its designated column. -/
lemma constantRows_inl_apply (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (τ : D.Φ) (h : Σ h : Fin (D.posRank j), Fin ((untwistedDescentPair j).colsPlus τ h))
    (a : Fin (2 * D.m)) (b : Fin (D.posRank j) ⊕ AddedIndex j) :
    constantRows j i Y τ (.inl h) a b = (1 : Matrix _ _ ℂ) b (constantRowUnitColumn j h.1 a) :=
  rfl

/-- At the full positive rank the chosen rows of `τ(Y)` occupy the W♭ block. -/
lemma constantRows_inr (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (τ : D.Φ) (k : Fin D.reducedHalfGap) :
    constantRows j i Y τ (.inr k) =
      fromCols 0 (fromCols 0 (fromCols ((Y.map (Φ τ)).submatrix (i.rows τ k) id) 0)) :=
  rfl

/-- The polynomial map ζ: the coordinates, in the columns X at the positive indices of W_j
(`firstColsCoord`), of the product P_V of the determinants det(𝖼; X z), with 𝖼 from
`constantRows j i Y` and the rows of variables indexed by V″. Here `firstColsCoord` reads P_V as a
polynomial in X with coefficients in z (`inFirstCols`) and takes its coordinate at a basis index of
weight μ⁺ (`WeylIndexFamily`). So each coordinate is a polynomial in the variables z in the columns
of W^add. -/
def stackedDetProdCoords (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E) :
    WeylIndexFamily (fun _ : NumberField.InfinitePlace D.E ↦ FirstFactorIndex j)
      (untwistedDescentPair j).colsPlus →
      MvPolynomial (NumberField.InfinitePlace D.E × FirstFactorIndex j × AddedIndex j) ℂ :=
  firstColsCoord (untwistedDescentPair j).colsPlus
    (stackedDetProd (posEquiv j) (constantRows j i Y))

/-- The coordinate at a Weyl basis index is obtained from the first columns of the determinant
product. -/
lemma stackedDetProdCoords_apply (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (l : WeylIndexFamily (fun _ : NumberField.InfinitePlace D.E ↦ FirstFactorIndex j)
      (untwistedDescentPair j).colsPlus) :
    stackedDetProdCoords j i Y l =
      firstColsCoord (untwistedDescentPair j).colsPlus
        (stackedDetProd (posEquiv j) (constantRows j i Y)) l := rfl

/-- The reduction homomorphism O_E/ϖ²Q → O_E/ϖ², where ϖ is the product of the chosen places and Q
the product of the places in `ϑ.Q`. -/
abbrev forgetTwist : (D.twistModulus ϑ 2).ResidueRing →+* (D.untwistedModulus 2).ResidueRing :=
  reduceToChosenModulusSq

/-- The datum Ψ^add on matrices `z` modulo ϖ²Q with columns in W^add, for the matrix Λ = `u` modulo
ϖ² (`D.untwistedModulus 2`, ϖ the product of the chosen places). It is `0` unless
the columns on E^{3m−j} and W♭ are those of the identity matrix on `FirstFactorIndex j`. In that
case it is ψ_Λ^inv(z′), the sum over `g` in GL_{3m}(O_E/ϖ²) of ψ_Λ (`ThetaLift.Rows.traceChar u`,
y ↦ ψ(tr(y Λ)) for a primitive additive character ψ) at z′ g, where z′ consists of the columns on
E^{3m} modulo ϖ². -/
def addedDatum (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (z : Matrix (FirstFactorIndex j) (AddedIndex j) (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  if z.submatrix id (Sum.map id Sum.inl) = inclMatrix (D.twistModulus ϑ 2).ResidueRing
    (.map (inr ∘ inr) id)
    then
    ∑ g : GL D.CarrierIndex _, traceChar u (z.toCols₂.toCols₂.map (forgetTwist ϑ) * g.1)
  else 0

/-- The coordinate l of the series Υ at h, for the choice `i`: the kernel of ((E^j)⁻, V″)
at (1, h), whose datum is the indicator of the columns of the identity matrix, times the class sum
over h′ in U(E^{3m}) of 𝖺(h′) χ′(h′) 𝖪[ζ_l]((1, h♭, h′), h). Here 𝖺χ′ is `New.Rows.carrierCoeff` at
the character χ′ = χ^j ϑ (`twistedChiMPow`), a class sum of theta kernels of (E^m, E^{3m}). 𝖪 is the
kernel of (W^add, V″) with both characters ν″ = `firstFactorChar` and the datum Ψ^add =
`New.Data.addedDatum` for the matrix Λ of `i`, and ζ = `New.Data.stackedDetProdCoords` is formed
with the short basis `D.shortRows` at the class h♭ of `i`. The first kernel has characters
`upsilonU1 ^ j` (υ on the norm-one ideles) and ν″, and `blockSumOne` forms the block diagonal point
(1, h♭, h′). -/
def leftSideSeries (bases : D.ShortRowBases) (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j))
    (l : WeylIndexFamily (fun _ : NumberField.InfinitePlace D.E ↦ FirstFactorIndex j)
      (untwistedDescentPair j).colsPlus) : ℂ :=
  modKernelStdSpace (stdSpace D.E (Fin j)).neg (upsilonU1 ^ j.val) (firstFactorChar ϑ j)
    (D.twistModulus ϑ 2)
      (Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (Sum.inl ∘ inr ∘ Sum.inl)) 1) 1 1 h *
    stdClassSum (stdLevel D.E D.CarrierIndex) fun c : Gf D.E D.CarrierIndex ↦
      carrierCoeff D.m (twistedChiMPow ϑ j) c *
        modKernelStdSpace (stdSpace D.E (AddedIndex j)) (firstFactorChar ϑ j) (firstFactorChar ϑ j)
          (D.twistModulus ϑ 2)
          (addedDatum ϑ j i.matrix) (stackedDetProdCoords j i.rowChoice (D.shortRows (bases := bases) i.rowChoice) l)
          (1, blockSumOne (1, blockSumOne (i.rowChoice.classRep, c))) h

end LineDefs

end New.Data

end
