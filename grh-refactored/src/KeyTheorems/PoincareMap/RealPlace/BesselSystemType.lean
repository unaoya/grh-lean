module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bessel.SchurBound
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import KeyTheorems.PoincareMap.RealPlace.Average
public import KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic

/-!
# Bessel systems of discrete series type

The sign frame identifies the form with its diagonal signs. The discrete
series type of a Bessel system specifies its formal degree, its Schur
coordinates and the integral that produces its full Bessel function.

## Relation to the literature

Source: new. Bessel systems of discrete series type, defined for this proof.
-/

open Analysis ClassField DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap Analysis.DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries

noncomputable section

section BesselType

open Matrix MeasureTheory

/-- A fixed unitary matrix p with pᴴJ₁p the diagonal matrix of the signs ε, where
J₁ = `MatrixAlgebra.Shape.J₁`. -/
class PoincareMap.DiscreteSeries.UnitarySignFrame (𝔰 : Shape)
    (ε : outParam (𝔰.BesselIndex → ℤˣ)) extends SignFrame 𝔰.J₁ ε where
  /-- The matrix `p` is unitary. -/
  mem_unitary : matrix.val ∈ unitary (Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)

/-- The Bessel system `B` has type `(l, kw)`: its full function is the Bessel function of the
discrete series of parameter `l`, with values in the representation of `H` of weight `kw`. -/
structure PoincareMap.BesselSeriesData.IsDiscreteSeriesBessel {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} {b : ℝ} {f : ℕ}
    [DiscreteSeries.UnitarySignFrame 𝔰 ε] (B : BesselSystem 𝔰 b f) (l : HCParam ε)
    (kw : ℕ → ℕ) where
  /-- The degree is given by Weyl's dimension polynomial at `l`. -/
  deg_eq : B.deg = weylDimensionPoly l
  /-- After an invertible change of coordinates `A`, the representation on the values is given by
  the transposed Schur matrix of weight `kw` at `gᵀ`. Here `Unit` is a set of places with one
  point. -/
  exists_conj_rep_eq_schur :
    letI V := WeylIndex 𝔰.κ fun _ : Unit ↦ kw
    ∃ (A : Matrix V B.Index ℂ) (A' : Matrix B.Index V ℂ),
      A * A' = 1 ∧
      A' * A = 1 ∧
      ∀ g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
        A * (B.rep g).val = (schur (fun _ ↦ kw) fun _ ↦ (g : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * A
  /-- The full function is fixed by right convolution with the kernel `l.dsKernel`, carried over
  from `USign ε` by the fixed frame. -/
  integral_dsKernel_mul (y : 𝔰.G₁) (i : B.Index) :
    ∫ x : USign ε, l.dsKernel x * B.besselFn .full (y * DiscreteSeries.frameEquiv.symm x) i =
      B.besselFn .full y i
  /-- The full function is `c ∫_R c_l(x⁻¹ s y) π(s)⁻¹ v ds` for a constant `c`, a point `x` and a
  vector `v`, and the integral converges absolutely. Here `c_l` is the coefficient of `l` and `π`
  is the representation of `R` that is given by `B.rep` on `H` and a character on `𝖴`. -/
  exists_eq_besselAverage : ∃ (c : ℝ) (x : 𝔰.G₁) (v : EuclideanSpace ℂ B.Index), ∀ y : 𝔰.G₁,
    Integrable (DiscreteSeries.besselIntegrand l B.rep x v y) 𝔰.besselGraphMeasure ∧
      B.besselFn .full y = c • DiscreteSeries.besselAverage l B.rep x v y

namespace PoincareMap.BesselSeriesData.IsDiscreteSeriesBessel

open Finset Nat

/-- If the weight seen by the source has only columns of height one below full height, its
representation has at most `(k + a) ^ k` coordinates when the number of such columns is at most `a`. -/
lemma card_index_le_add_pow_of_oneRow {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} {b : ℝ} {f : ℕ}
    [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε] {B : BesselSystem 𝔰 b f}
    {l : HCParam ε} {kw : ℕ → ℕ} (h : IsDiscreteSeriesBessel B l kw) {a : ℕ}
    (hk : 1 < 𝔰.k) (h_first : kw 1 ≤ a)
    (h_row : ∀ i : ℕ, 0 < i → i < 𝔰.k → kw i = if i = 1 then kw 1 else 0) :
    Fintype.card B.Index ≤ (𝔰.k + a) ^ 𝔰.k := by
  obtain ⟨A, A', hAA', hA'A, -⟩ := h.exists_conj_rep_eq_schur
  let e := oneRowMonomialEquiv (.refl 𝔰.κ) hk h_row
  calc Fintype.card B.Index
    _ = #((univ : Finset 𝔰.κ).finsuppAntidiag (kw 1)) := by
      rw [A'.square_of_invertible A hA'A hAA', ← card_eq_of_equiv_fintype e.symm]
    _ = (𝔰.k + kw 1 - 1).choose (kw 1) := by
      rw [card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]
    _ ≤ (𝔰.k + kw 1).choose 𝔰.k := by grw [sub_le, choose_symm_add]
    _ ≤ (𝔰.k + a) ^ 𝔰.k := by grw [choose_le_pow, h_first]

end PoincareMap.BesselSeriesData.IsDiscreteSeriesBessel

end BesselType

end
