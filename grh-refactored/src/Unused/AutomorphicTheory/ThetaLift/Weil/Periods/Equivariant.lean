module

public import AutomorphicTheory.ThetaLift.Weil.Periods.Equivariant
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import Representations.UnitaryGroups.Weil.Periods.Grading

section Equivariant

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

open MeasureTheory Matrix
noncomputable section
namespace ThetaLift
end ThetaLift
namespace UnitaryGroups.Grading
variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

variable [WeilData E]

variable {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) X κ e)

variable {Y} in
/-- An equivariant Bessel function on an odd string vanishes if its
restriction to the embedded definite block vanishes. -/
lemma IsEquivariant.eq_zero_of_inclX {W : Y.besselGroup → ℂ}
    (hW : Y.IsEquivariant W) (hs : Odd s)
    (h₀ : ∀ a : G E (1 : X → ℤˣ), W ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = 0) :
    W = 0 := by
  funext r
  simp only [hW.apply_eq_unipotentChar_mul_inclX hs r, h₀, mul_zero, Pi.zero_apply]

end UnitaryGroups.Grading

end
end

end Equivariant
