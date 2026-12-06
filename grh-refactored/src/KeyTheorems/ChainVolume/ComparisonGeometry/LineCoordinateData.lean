module

public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData

/-!
# Coordinate data for the first-factor series

The choice of a class and rows determines the constant rows of the determinant product
and hence its coordinates in the Weyl basis. The finite datum and the theta series use
those coordinates at the added definite space.

## Main definitions

* `Exchange.constantRows` gives the constant rows of each determinant.
* `Exchange.stackedDetProdCoords` gives the Weyl coordinates of their product.
* `Exchange.addedDatum` and `Exchange.leftSideSeries` give the datum and the series.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open ChainVolume

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

open _root_.Exchange (positiveColumnEquiv constantRowUnitColumn)

open _root_.Exchange (CarrierIndex FlatIndex FirstFactorIndex AddedIndex)

open _root_.Exchange (firstFactorChar)

noncomputable section

namespace Exchange

open NumberField Matrix

variable {E : Type} [Field E] [CMType E] {m j extra : ℕ} {π : 𝓞 E}
  {R : Type} {modulus : Modulus E}

/-- The chosen representative of the class. -/
abbrev RowChoice.classRep (i : RowChoice m extra π) : Gf E (FlatIndex m) := i.1.out

/-- For each infinite place and each list, the selected rows. -/
abbrev RowChoice.rows (i : RowChoice m extra π) :
    InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m := i.2

/-- The residue matrix of a choice. -/
abbrev ChoiceIndex.matrix (i : ChoiceIndex R m j extra π modulus) :
    Matrix (CarrierIndex m) (FirstFactorIndex R m j) modulus.ResidueRing := i.1

/-- The class and the selected rows. -/
abbrev ChoiceIndex.rowChoice (i : ChoiceIndex R m j extra π modulus) : RowChoice m extra π := i.2

open Sum Rows ThetaLift.Rows

/-- `addedDatum m j modulus chosen reduce u z =
∑ g : GL (CarrierIndex m) chosen.ResidueRing, traceChar u (z.toCols₂.toCols₂.map reduce * g.1)`
when the prescribed columns form the identity inclusion, and is zero otherwise. -/
def addedDatum
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (modulus chosen : Modulus E) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (z : Matrix (FirstFactorIndex n m j) (AddedIndex m j) modulus.ResidueRing) : ℂ :=
  if z.submatrix id (Sum.map id Sum.inl) = inclMatrix modulus.ResidueRing (.map (inr ∘ inr) id)
  then
    ∑ g : GL (CarrierIndex m) _, traceChar u (z.toCols₂.toCols₂.map reduce * g.1)
  else 0

/-- The rows of `constantRows m stage rank columnCount rows Y τ` are indexed by
`(Σ h : Fin rank, Fin (columnCount τ h)) ⊕ Fin extra`. The first summand gives unit
rows at the designated columns, and the second gives `(Y.map (Φ τ)).submatrix (rows τ k) id`
in the definite block. -/
def constantRows
    {E : Type} [Field E] [CMType E] (m stage rank : ℕ) {extra : ℕ}
    (columnCount : NumberField.InfinitePlace E → ℕ → ℕ)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (τ : NumberField.InfinitePlace E) :
    DetIndex (fun h : Fin rank ↦ columnCount τ h) extra →
      Matrix (Fin (2 * m)) (Fin rank ⊕ AddedIndex m stage) ℂ :=
  (fun h ↦ (inclMatrix ℂ (constantRowUnitColumn m stage rank h.1))ᵀ) ⊕ᵥ
    fun k : Fin extra ↦ fromCols 0 (fromCols 0 (fromCols ((Y.map (Φ τ)).submatrix (rows τ k) id) 0))

/-- Below the positive rank, each constant row is a unit row at the
designated column. -/
lemma constantRows_inl_apply
    {E : Type} [Field E] [CMType E] (m stage rank : ℕ) {extra : ℕ}
    (columnCount : NumberField.InfinitePlace E → ℕ → ℕ)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (τ : NumberField.InfinitePlace E)
    (h : Σ h : Fin rank, Fin (columnCount τ h)) (a : Fin (2 * m)) (b : Fin rank ⊕ AddedIndex m stage) :
    constantRows m stage rank columnCount rows Y τ (.inl h) a b =
      (1 : Matrix _ _ ℂ) b (constantRowUnitColumn m stage rank h.1 a) :=
  rfl

/-- At the full positive rank, put the selected basis rows in the definite
block. -/
lemma constantRows_inr
    {E : Type} [Field E] [CMType E] (m stage rank : ℕ) {extra : ℕ}
    (columnCount : NumberField.InfinitePlace E → ℕ → ℕ)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (τ : NumberField.InfinitePlace E) (k : Fin extra) :
    constantRows m stage rank columnCount rows Y τ (.inr k) =
      fromCols 0 (fromCols 0 (fromCols ((Y.map (Φ τ)).submatrix (rows τ k) id) 0)) :=
  rfl

/-- The row rank with negative padding is the positive rank plus the
negative carrier rank. -/
lemma rowRank_add_stage_eq_posRank_add_chainLength (r k m j : ℕ)
    (hr : r + 1 = k + m) (hk : 0 < k) :
    r + j = DiscreteSeries.positiveRankAt k j + m := by
  unfold DiscreteSeries.positiveRankAt
  omega

/-- `stackedDetProdCoords columnCount order rows =
firstColsCoord columnCount (stackedDetProd order rows)` gives the Weyl coordinates of the
product of stacked determinants in the first columns. -/
def stackedDetProdCoords
    {Φ a N L : Type} [Fintype Φ] [Fintype a] [DecidableEq a] [Fintype N]
    [DecidableEq N] [Fintype L] [DecidableEq L] {rank : ℕ} {ι : Φ → Type}
    [∀ τ, Fintype (ι τ)] (columnCount : Φ → ℕ → ℕ)
    (order : a ⊕ N ≃ Fin rank ⊕ L) (rows : ∀ τ, ι τ → Matrix a (Fin rank ⊕ L) ℂ) :
    WeylIndexFamily (fun _ : Φ ↦ N) columnCount → MvPolynomial (Φ × N × L) ℂ :=
  firstColsCoord columnCount (stackedDetProd order rows)

/-- Coordinate `l` of the first-factor series at `h`. The theta kernel on the negative
space has characters υ^j and ν and finite datum given by the identity columns. The other
factor is the carrier-weighted class sum of the added-space kernel with characters ν, ν,
datum `addedDatum`, and polynomial ζ_l at the block-diagonal point `(1, rowRep, c)`.
The character χ enters the carrier coefficient. -/
def leftSideSeries
    {E n ι : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (modulus chosen : Modulus E) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (ν χ : AutChar E) (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (rowRep : Gf E (FlatIndex m))
    (ζ : ι → MvPolynomial (InfinitePlace E × FirstFactorIndex n m j × AddedIndex m j) ℂ)
    (h : Gf E (FirstFactorIndex n m j)) (l : ι) : ℂ :=
  modKernelStdSpace (stdSpace E (Fin j)).neg (WeilData.upsilonU1 ^ j) ν modulus
      (Pi.single (inclMatrix modulus.ResidueRing (Sum.inl ∘ inr ∘ Sum.inl)) 1) 1 1 h *
    stdClassSum (stdLevel E (CarrierIndex m)) fun c : Gf E (CarrierIndex m) ↦
      ThetaLift.Rows.carrierCoeff m χ c *
        modKernelStdSpace (stdSpace E (AddedIndex m j)) ν ν modulus
          (addedDatum (n := n) m j modulus chosen reduce u) (ζ l)
          (1, U.blockSumOne (1, U.blockSumOne (rowRep, c))) h

end Exchange

end
