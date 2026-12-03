module

public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.SemilocalProducts
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.BesselVector

/-!
# The modulus of a semilocal unit

The product formula expresses the modulus at the selected finite places using archimedean norms.

## Relation to the literature

Source: undetermined. General facts on the product formula for the modulus of a semilocal unit; no
reference is recorded here.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open NumberField ENNReal Filling

variable {E : Type} [Field E] [CMType E] {T : Finset (FinPlace E)} [T.StarStable]
  [P : IntegralPlace (LocProd T)]

/-- Let `P` be a structure of a finite place on the product of the completions at `T`, with modulus
`P.modulus`. Let `x` and `x⁻¹` lie in the ring `ratIntegralOff T` of `T`-integers of `E`. Then the
square root of `P.modulus` at the component `evalPlaces T x` of `x` at `T` is the inverse of the
product of the absolute values `‖Φ v x‖` over the infinite places `v`, with `Φ v` the chosen
embedding. -/
theorem IntegralPlace.modulus_evalPlaces_rpow_half {x : Eˣ}
    (hx : x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T) :
    P.modulus (evalPlaces T x.val) ^ (2⁻¹ : ℝ) = (∏ v : InfinitePlace E, ‖Φ v x.val‖ₑ)⁻¹ := by
  obtain ⟨hx_int, hx_inv⟩ := hx
  let u : (LocProd T)ˣ := x.map (ratToPlaces T).1
  -- The product formula: the inequality `sqrt_genIndex_le_prod_norm` for `x` and for `x⁻¹` gives
  -- equality.
  have h_prod : √(genIndex u.1) = ∏ v : InfinitePlace E, ‖Φ v x.1‖ := by
    refine (sqrt_genIndex_le_prod_norm T x.ne_zero hx_int).antisymm ?_
    simpa [u, genIndex_eq_inv_prod_norm] using
      inv_anti₀ (Real.sqrt_pos.2 (genIndex_pos u⁻¹))
        (sqrt_genIndex_le_prod_norm T x⁻¹.ne_zero hx_inv)
  have h_modulus : P.modulus (evalPlaces T x.val) = (ENNReal.ofReal √(genIndex u.1) ^ 2)⁻¹ :=
    inv_eq_iff_eq_inv.1 (P.inv_modulus_eq_sqrt_genIndex_sq u)
  rw [h_modulus, h_prod]
  simp [inv_rpow, ← rpow_natCast_mul, ofReal_prod_of_nonneg]

end PoincareMap.Floors
