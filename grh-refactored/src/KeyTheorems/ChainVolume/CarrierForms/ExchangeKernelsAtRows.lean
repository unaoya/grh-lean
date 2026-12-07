module

public import KeyTheorems.ChainVolume.CarrierForms.ClassSumExchanges
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinateData

/-!
# Exchange kernels from selected rows

The third exchange uses the polynomial of a determinant product. The first-factor series uses
the Weyl coordinates of the same product. Both constructions take the rows, class matrix and
column order as data.

## Main definitions

* `Exchange.thirdExchangeKernelAtRows` evaluates the third-exchange kernel.
* `Exchange.firstFactorSeriesAtRows` evaluates the first-factor series in Weyl coordinates.

## Relation to the literature

Source: new. These definitions assemble the row data and the theta kernels used in the
comparison of chain volumes.
-/

open ClassField NumberFields SchurModule SchurModule.Rows UnitaryGroups Weil WeilData

@[expose] public section

noncomputable section

namespace Exchange

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The third-exchange theta kernel for the determinant product built from the selected rows
and the class matrix. The positive columns are relabelled by `insertPos ∘ Sum.inl`. -/

def thirdExchangeKernelAtRows
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) (m j rank : ℕ) {extra : ℕ}
    (a b : AutChar E) (modulus : Modulus E)
    (Ψ : Matrix (FirstFactorIndex n m j)
      (CarrierIndex m ⊕ FirstFactorIndex n m j) modulus.ResidueRing → ℂ)
    (cols : NumberField.InfinitePlace E → ℕ → ℕ)
    (order : Fin (2 * m) ⊕ FirstFactorIndex n m j ≃ Fin rank ⊕ AddedIndex m j)
    (insertPos : (Fin rank ⊕ AddedIndex m j) ⊕ Fin m ≃
      CarrierIndex m ⊕ FirstFactorIndex n m j)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E)
    (g : G E s) (rowRep : Gf E (FlatIndex m))
    (h' : Gf E (CarrierIndex m)) (h : Gf E (FirstFactorIndex n m j)) : ℂ :=
  Exchange.thirdExchangeKernel V m j a b modulus Ψ
    (renameRowsCols id (insertPos ∘ Sum.inl)
      (stackedDetProd order (Exchange.constantRows m j rank cols rows Y)))
    g rowRep h' h

/-- The first-factor series in Weyl coordinates, with the determinant product built from
the selected rows and the class matrix. -/
def firstFactorSeriesAtRows
    (n : Type) [Fintype n] [DecidableEq n] (m j rank : ℕ) {extra : ℕ}
    (modulus chosen : Modulus E) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (ν χ : AutChar E) (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (cols : NumberField.InfinitePlace E → ℕ → ℕ)
    (order : Fin (2 * m) ⊕ FirstFactorIndex n m j ≃ Fin rank ⊕ AddedIndex m j)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (rowRep : Gf E (FlatIndex m)) :
    Gf E (FirstFactorIndex n m j) →
      WeylIndex (FirstFactorIndex n m j) cols → ℂ :=
  Exchange.leftSideSeries (n := n) m j modulus chosen reduce ν χ u rowRep
    (Exchange.stackedDetProdCoords cols order (Exchange.constantRows m j rank cols rows Y))

end Exchange

end
