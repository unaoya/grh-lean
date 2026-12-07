module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic
public import AutomorphicTheory.AutomorphicForm.Adelic.QuotientMeasure.IwasawaUnfolding
public import Representations.DiscreteSeries.FlenstedJensen.KernelFixes

section RealConvolution

open Analysis AutomorphicForm ClassField DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace Analysis.IsIdempotentKernel
end Analysis.IsIdempotentKernel

@[expose] public section

section RealConvolution

open MeasureTheory Finset Matrix.Norms.L2Operator CompactlySupported Asymptotics

namespace AutomorphicForm

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ} {α : GInf E s → ℂ}

/-- The complex conjugate of a cusp kernel of order `B` is a cusp kernel of order `B`. -/
theorem IsCuspKernel.star {B : ℕ} {e : GInf E s → ℂ} (he : IsCuspKernel B e) :
    IsCuspKernel B (star e) where
  continuous := he.continuous.star
  integrable := (starL' ℝ).integrable_comp_iff.2 he.integrable
  apply_inv g := by simp [he.apply_inv]
  apply_one_ne_zero := by simpa using he.apply_one_ne_zero
  convolution_eq x y := by
    simpa [← integral_conj] using congrArg (starRingEnd ℂ) (he.convolution_eq x y)
  integrable_moment := by simpa using he.integrable_moment
  exists_bump := he.exists_bump.elim fun α hα ↦
    -- Conjugate the equation `α ∗ e = e`.
    ⟨Star.star α, fun y ↦ by simpa [← integral_conj] using congrArg (starRingEnd ℂ) (hα y)⟩
  decay := by simpa using he.decay

end AutomorphicForm

end RealConvolution
end

end RealConvolution
