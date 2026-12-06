module

public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import Foundations.LinearAlgebra.General.Topology

/-! # Lie algebra and unitary representations on complex vector spaces -/

open MatrixAlgebra

@[expose] public section


namespace DiscreteSeries

open Matrix Module Norms.L2Operator

variable {n : Type} [Fintype.{0} n] [DecidableEq n]
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
variable {J : Matrix n n ℂ} (A : ℕ) (π : U J →* X →L[ℂ] X)

/-- The representation π of U(J) on X is strongly continuous with ‖π(g)‖ ≤ c‖g‖^A, and the
bounded form B is hermitian, positive definite and π-invariant. -/
structure IsUnitaryRep (B : X →L⋆[ℂ] X →L[ℂ] ℂ) where
  /-- `π` is strongly continuous: each orbit map `g ↦ π g x` is continuous. -/
  continuous (x : X) : Continuous (π · x)
  /-- The form `B` is invariant under `π`. -/
  invariant (g : U J) (x y : X) : B (π g x) (π g y) = B x y
  /-- The form `B` is hermitian. -/
  conj_symm (x y : X) : starRingEnd ℂ (B x y) = B y x
  /-- The form `B` is positive definite. -/
  pos : ∀ x ≠ (0 : X), 0 < (B x x).re
  /-- Polynomial growth: ‖π(g)‖ ≤ c‖g‖^A for a constant `c`, with the ℓ² operator norm of `g`. -/
  growth : ∃ c : ℝ, ∀ g : U J, ‖π g‖ ≤ c * ‖g.1.1‖ ^ A

end DiscreteSeries

namespace DiscreteSeries

open Matrix Module Norms.L2Operator

/-- A gl_n(ℂ)-module structure on a complex vector space M: a linear map from n×n matrices to
endomorphisms of M that respects commutators. -/
structure GlModule (n M : Type*) [Fintype n] [AddCommGroup M] [Module ℂ M] where
  /-- The action: a linear map from complex `n × n` matrices to endomorphisms of `M`. -/
  ρ : Matrix n n ℂ →ₗ[ℂ] End ℂ M
  /-- The action takes the commutator of two matrices to the commutator of their operators. -/
  map_bracket (X Y : Matrix n n ℂ) : ρ (X * Y - Y * X) = ρ X * ρ Y - ρ Y * ρ X

end DiscreteSeries
