module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylValueSpace

/-!
# Integrality of conjugate Weyl coordinates at finite adelic points

## Relation to the literature

Source: undetermined.
-/

open ClassField NumberFields SchurModule UnitaryGroups

@[expose] public section

noncomputable section

namespace AutomorphicForm

open NumberField ComplexConjugate

/-- Every conjugate coordinate vector is integral at its finite adelic point for the conjugate
embedding. This is the component form of `New.Rows.IsIntegralFormTuple`. -/
def IsIntegralConjugateWeylTuple
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] {κ : InfinitePlace E → ℕ → ℕ}
    (φ : PadicPlace p) (e : InfinitePlace E → ℤ) (g : I → Gf E n)
    (ζ : PiLp 2 fun _ : I ↦ WeylValueSpace n κ) : Prop :=
  ∀ i : I, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) κ e (g i) (star (ζ i)) ≤ 1

end AutomorphicForm
