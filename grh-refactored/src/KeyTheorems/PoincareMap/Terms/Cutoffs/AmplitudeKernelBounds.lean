module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bessel.UnipotentHaarMeasure
public import KeyTheorems.PoincareMap.Terms.Cutoffs.Packing

/-!
# Bounds for Bessel kernels and amplitudes

The archimedean Bessel kernel is continuous. The norm of an amplitude is
bounded by the integral of the pointwise bounds for its kernel.

## Relation to the literature

Source: new. Bounds for the Bessel kernels and amplitudes of the Poincaré map estimate, shown for
this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

section AmplitudeBounds

open Fintype NumberField

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : BesselSeriesData E 𝔰} {γ : S.G E}
  {side : FullOrCut}

/-- Each coordinate of the product of the local Bessel functions is continuous on G_∞. -/
@[fun_prop]
lemma continuous_besselFn (i : S.BesselCoord) :
    Continuous fun y : InfinitePlace E → 𝔰.G₁ ↦ S.besselFn side y i := by
  fun_prop [besselFn]

/-- The kernel `y ↦ W(y) ⊗ W(γ⁻¹ y)^*` is continuous on G_∞. -/
@[fun_prop]
lemma continuous_besselKernel : Continuous (S.besselKernel side γ) := by fun_prop [besselKernel]

/-- The norm of `W(y) ⊗ W(γ⁻¹ y)^*` is the product of the norms of the local factors. The factor at
the infinite place `v` is the Bessel function `(S.besselSystem v).besselFn side`, full or cut
according to `side`, and `S.ratToInf γ` is the image in G_∞ of the rational element `γ`. -/
lemma enorm_besselKernel (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselKernel side γ y‖ₑ =
      (∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ := by
  -- Square both sides: the sum over pairs of tuples of indices of the squared coordinates factors
  -- as a product over the places, for each of the two tensor factors.
  simp only [enorm]
  norm_cast
  rw [← sq_eq_sq₀ zero_le zero_le]
  simp [EuclideanSpace.nnnorm_eq, besselKernel, besselFn, mul_pow, ← Finset.prod_pow, sum_prod_type,
    prod_sum, sum_mul_sum]

/-- The norm of the amplitude `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of
the norm of its integrand. -/
lemma enorm_amplitude_le (c c' : S.Classes) :
    ‖S.amplitude side c c' γ‖ₑ ≤ S.amplitudeMajorant side c c' γ := by
  grw [amplitude, MeasureTheory.enorm_integral_le_lintegral_enorm, enorm_toReal_smul_le,
    amplitudeMajorant]

end PoincareMap.BesselSeriesData

end AmplitudeBounds
