module

public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts

/-! # Denominators of projections to theta lifts

An endomorphism of the lifted subspace clears the denominators of the
orthogonal projections of integral forms that are orthogonal to the false lifts.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace ThetaLift.Selmer
end ThetaLift.Selmer

@[expose] public section


open Exchange

namespace ThetaLift.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open LinearMap Complex LevelPlaces.LevelForm Submodule Module

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n]

/-- The endomorphism `Λ` makes the projection to `Z` integral at `ι` on integral forms
orthogonal to the false lifts. Its determinant has norm at least
`exp (-(dim Z) · #r · β)` at `ι`. -/
def ClearsProjectionAt {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)
    (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (β : ℝ) (Λ : Module.End ℂ Z) : Prop :=
  Real.exp (-(finrank ℂ Z * (Fintype.card r * β))) ≤ ‖ι Λ.det‖ ∧
  ∀ y ∈ IntegralForm (PadicPlace.ofIso ι),
    O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
    (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ IntegralForm (PadicPlace.ofIso ι)

/-- There is an endomorphism that clears the projection at `ι` with logarithmic bound `β`
per dimension and row. With the same operator, the pairing of each cleared projection
with a form integral at every place above `p` has norm at most `1` at `ι`. -/
def DenominatorLe {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)
    (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ Z, ClearsProjectionAt ι O e₀ Z β Λ ∧
    ∀ y ∈ IntegralForm (PadicPlace.ofIso ι),
      O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
      ∀ y' : O.FormV, (∀ j : PadicPlace p, y' ∈ IntegralForm j) →
        ‖ι (inner ℂ y' (Λ (Z.orthogonalProjectionOnto y) : O.FormV))‖ ≤ 1

end ThetaLift.Selmer
