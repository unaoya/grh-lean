module

public import Foundations.LinearAlgebra.General.LinearAlgebra.HermitianMatrices

/-!
# The metric on complex unitary groups

Pull back the operator norm distance along the closed embedding into the complex matrices.
The resulting metric has compact norm sublevels.
-/

open Analysis MatrixAlgebra

@[expose] public section

open U Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} [IsHermitianInvolution J]

/-- The distance on `U J` is the operator norm of the difference of matrices. -/
noncomputable instance : MetricSpace (U J) := isClosedEmbedding_U.toIsEmbedding.comapMetricSpace _

theorem MatrixAlgebra.isCompact_U_norm_le (T : ℝ) : IsCompact {y : U J | ‖(y : Matrix n n ℂ)‖ ≤ T} := by
  simpa [Set.preimage] using
    isClosedEmbedding_U.isCompact_preimage (isCompact_closedBall (0 : Matrix n n ℂ) T)
