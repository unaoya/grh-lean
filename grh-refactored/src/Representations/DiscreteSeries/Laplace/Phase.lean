module

public import Representations.DiscreteSeries.SteepParameters
public import Foundations.LinearAlgebra.General.LinearAlgebra.MatricesNearIdentity

/-!
# Steep parameters and the setting of Laplace's method

This file begins the localization near the compact subgroups. It concerns a group `S` that maps to
`U(ε) × U(η)`, for two vectors of signs `ε` and `η`, together with the parameters of two discrete
series. Let `μ` and `μ'` be the diagonal matrices of the weights of their lowest `K`-types. Among
other properties, the function `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` of the image `(g, g')` of
`s`, the difference of the two phases, is additive and purely imaginary.
The file defines the phase difference `DiscreteSeries.HCParam.phase`, steep parameters, the properties
`DiscreteSeries.IsLaplaceDatum` and the integrand `DiscreteSeries.HCParam.laplaceIntegrand`. It also
proves the polar decomposition of an invertible matrix.

## Main definitions and results

* `DiscreteSeries.IsLaplaceDatum`: the properties of `j : S →* U(ε) × U(η)` and `φ` that
  Laplace's method uses; `DiscreteSeries.HCParam.laplaceIntegrand` is the function that is integrated.
* `DiscreteSeries.IsSteep`: the parameter `l` for the signs `ε` is steep with respect to `B`
  and the splitting `e : X ⊕ Fin M ≃ n` of the coordinates.

Notions from other files:
* `MatrixAlgebra.USign ε`: the unitary group `U(ε)` of the diagonal matrix `signMatrix ε` of the signs `ε`.
* `DiscreteSeries.HCParam.lowestKType l`: the highest weight of the lowest `K`-type of the parameter `l`.
* `DiscreteSeries.HCParam.dsCoeff l`: the matrix coefficient of that `K`-type, as a function of a matrix.

## Relation to the literature

See `Representations.DiscreteSeries.Laplace.Localization` for related work.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields

namespace DiscreteSeries.HCParam
end DiscreteSeries.HCParam

@[expose] public section


noncomputable section

section Localization

open Finset Matrix Complex ComplexConjugate Set ComplexOrder Int DiscreteSeries.HCParam

namespace DiscreteSeries
section  -- was `namespace DiscreteSeries`
open MatrixAlgebra.DiscreteSeries

open MatrixOrder in
/-- For an invertible matrix `a`, the polar decomposition is
`a = (a * (CFC.abs a)⁻¹) * CFC.abs a`. The first factor is unitary and the second is positive
semidefinite. -/
lemma polarFactors_spec {X : Type} [Fintype X] [DecidableEq X] {a : Matrix X X ℂ}
    (ha : IsUnit a) :
    let z := CFC.abs a
    let k := a * z⁻¹
    k ∈ unitaryGroup X ℂ ∧ z.PosSemidef ∧ a = k * z := by
  let z : Matrix X X ℂ := CFC.abs a
  have hz : z.PosSemidef := (CFC.abs_nonneg a).posSemidef
  have hz_sq : z * z = aᴴ * a := CFC.abs_mul_abs a
  have hz_det : IsUnit z.det := (isUnit_iff_isUnit_det z).1
    (isUnit_of_mul_isUnit_left (y := z) (by simpa [hz_sq] using ha.star.mul ha))
  refine ⟨mem_unitaryGroup_iff'.2 ?_, hz,
    (nonsing_inv_mul_cancel_right _ _ hz_det).symm⟩
  calc star (a * z⁻¹) * (a * z⁻¹) = z⁻¹ * (z * z) * z⁻¹ := by
        simp [hz_sq, star_eq_conjTranspose, hz.isHermitian.inv.eq, mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul_cancel_left _ _ hz_det, mul_nonsing_inv _ hz_det]

open Norms.Frobenius

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} (l : HCParam ε) {η : m → ℤˣ} (k : HCParam η)
  (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) (φ : S → ℂ)

/-! ### The setting of Laplace's method -/

open DiscreteSeries.HCParam in
/-- The difference `tr (μ Y) - tr (μ' Y')` of the two phases at `x = (Y, Y')`, where `μ` and `μ'`
are the weights of the lowest `K`-types of `l` and `k`, as diagonal matrices. -/
def _root_.DiscreteSeries.HCParam.phase (x : Matrix n n ℂ × Matrix m m ℂ) : ℂ :=
  (intDiagonal l.lowestKType * x.1).trace - (intDiagonal k.lowestKType * x.2).trace

/-- The pair `(g - 1, g' - 1)` for the two components `g`, `g'` of `j s`. -/
abbrev subOnePair (s : S) : Matrix n n ℂ × Matrix m m ℂ :=
  ((((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1, (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1)

open DiscreteSeries.HCParam in
/-- The function to which Laplace's method applies: the coefficient of `l` at the first
component of `j s`, times the conjugate of the coefficient of `k` at the second, times
`exp (-φ s)`, for a function `φ` on `S` (under `IsLaplaceDatum`, the difference of the two phases).
-/
def _root_.DiscreteSeries.HCParam.laplaceIntegrand (s : S) : ℂ :=
  l.dsCoeff (j s).1 * conj (k.dsCoeff (j s).2) * cexp (-φ s)

open DiscreteSeries.HCParam in
/-- At a point with imaginary phase, the modulus of the Laplace integrand is the product of the
moduli of the two discrete series coefficients. -/
lemma _root_.DiscreteSeries.HCParam.norm_laplaceIntegrand_of_re_eq_zero
    (s : S) (hφ : (φ s).re = 0) :
    ‖l.laplaceIntegrand k j φ s‖ = ‖l.dsCoeff (j s).1‖ * ‖k.dsCoeff (j s).2‖ := by
  simp [laplaceIntegrand, Complex.norm_exp, hφ]

/-- The properties of `j : S →* U(ε) × U(η)` and `φ` that Laplace's method uses: `l` is steep, the
difference of the two phases is an additive and imaginary function `φ`, the two traces agree, the
weights of `k` are nonnegative, at most `3 B` if `η` takes both signs, and zero on the image of
`τ`, where the signs are `+1`, and the image of `j` contains a diagonal copy of `U(X)`. -/
structure IsLaplaceDatum (lift : Matrix X X ℂ → S) : Prop extends IsSteep l B e where
  /-- `φ s` is the difference of the two phases at `j s - 1`. -/
  phase_eq (s : S) : l.phase k (subOnePair j s) = φ s
  /-- The two components of `j s`, minus `1`, have the same trace. -/
  trace_eq (s : S) : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  /-- The function `φ` is additive. -/
  phase_mul (s t : S) : φ (s * t) = φ s + φ t
  /-- The function `φ` is purely imaginary. -/
  re_phase_eq_zero (s : S) : (φ s).re = 0
  /-- In the second factor the sign is `+1` and the weight `k.lowestKType` is `0` on the image
  of `τ`. -/
  sign_weight_right (x : X) : η (τ x) = 1 ∧ k.lowestKType (τ x) = 0
  /-- The weight `k.lowestKType` is nonnegative, and at most `3 B` at each index whose sign
  differs from that of some other index; if `η` takes both signs, this is every index. -/
  weight_nonneg_and_le (i i' : m) : 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B)
  /-- The image of `j` contains a diagonal copy of `U(X)`, placed by `e` in the first factor and by
  `τ` in the second: `inclMatrix ℂ σ` is the matrix of the map `σ` of indices, whose column `x`
  is the standard basis vector at `σ x`. -/
  diagonal_spec : ∀ u ∈ unitaryGroup X ℂ,
    subOnePair j (lift u) =
      (inclMatrix ℂ (e ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e ∘ Sum.inl))ᴴ,
        inclMatrix ℂ τ * (u - 1) * (inclMatrix ℂ τ)ᴴ)

end
end DiscreteSeries

end Localization

end
