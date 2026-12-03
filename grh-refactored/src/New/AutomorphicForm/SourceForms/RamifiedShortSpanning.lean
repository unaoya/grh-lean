module

public import New.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.AutomorphicForm.General.CentralDifferenceSpanning
public import New.AutomorphicForm.SourceForms.RamificationProjection

/-!
# Short spanning forms

Bounds on the ramifying operator give a short spanning family for ramified source forms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil


@[expose] public section

noncomputable section

namespace New.Data

open NumberField Matrix Finset Fintype Submodule Space Rows Norms.L2Operator MvPolynomial
open Representation Module Valued Subgroup

/-- The threshold for a short spanning family of ramified source forms. The factor `4 ^ D.f`
pays for the difference operators of the ramifying projection. -/
def shortSpanningThreshold {P : Parameters} (D : Data P) : ℝ :=
  4 ^ D.f * (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) ^
    (6 * (D.k * D.f + D.f * D.a))

lemma shortSpanningThreshold_pos {P : Parameters} (D : Data P) :
    0 < D.shortSpanningThreshold := by
  have hf : 0 < D.f := Fintype.card_pos
  rw [shortSpanningThreshold, shortBasisConst, card_X, Data.n_apply_zero]
  positivity [D.k_pos, hf, (NeZero.pos D.q₁), P.d_prime.pos]

/-- The short-basis threshold is at most `exp D.errorUnit`. -/
lemma shortSpanningThreshold_le_exp_errorUnit {P : Parameters} (D : Data P) :
    D.shortSpanningThreshold ≤ D.errorUnit.exp := by
  have h_bound : 4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ D.errorUnit.exp :=
    Real.le_exp_of_log_le D.le_of_hasLogBound
  simpa [shortSpanningThreshold] using h_bound

end New.Data

end
