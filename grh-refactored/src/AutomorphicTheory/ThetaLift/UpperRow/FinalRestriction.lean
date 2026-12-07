module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BlockPeriods
public import Representations.UnitaryGroups.Weil.Periods.Grading

/-! # Periods at the final restriction of a lift chain -/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

open AutomorphicForm.Seesaw Fintype Matrix MeasureTheory

namespace AutomorphicForm.Seesaw

open NumberField

/-- The restriction period coefficient is the block period coefficient times the Weyl dimension
and the scale: `blockPeriodCoefficient e₀ e hσ A t v * card (WeylIndex ι κ₀) * scale`. -/
noncomputable def scaledBlockPeriodCoefficient
    {E ι X : Type} [Field E] [CMType E] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
    {κ₀ κ : InfinitePlace E → ℕ → ℕ} {σ : ι ⊕ Unit ≃ X}
    (e₀ e : InfinitePlace E → ℤ)
    (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι → ℤˣ) ⊕ᵥ 1)
    (A : Matrix (WeylIndex ι κ₀) (WeylIndex X κ) ℂ)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (v : WeylIndex ι κ₀ → ℂ) (scale : ℂ) : ℂ :=
  blockPeriodCoefficient e₀ e hσ A t v * card (WeylIndex ι κ₀) * scale

end AutomorphicForm.Seesaw

end
