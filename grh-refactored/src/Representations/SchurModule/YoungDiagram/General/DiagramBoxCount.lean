module

public import Foundations.LinearAlgebra.Base

/-! # Box counts in truncated diagrams -/

@[expose] public section


namespace ThetaFunction

/-- The number of boxes in the columns of height below `N`, where `κ τ h` is the number of columns
of height `h` at the place `τ`. -/
abbrev boxes {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ τ : Φ, ∑ h ∈ Finset.range N, h * κ τ h

end ThetaFunction
