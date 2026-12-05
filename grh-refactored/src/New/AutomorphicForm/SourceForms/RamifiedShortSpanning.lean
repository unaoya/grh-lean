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

namespace AutomorphicForm

open NumberField

/-- The short-basis bound, with the factor for ramifying differences, is positive
in positive rank and at positive modulus. -/
lemma ramifiedShortSpanningBound_pos {E n : Type*} [Field E] [NumberField E] [Fintype n]
    {d : ℕ} (hd : 0 < d) (h_rank : 0 < Fintype.card n) (s M : ℕ) :
    0 < (4 : ℝ) ^ s * (Space.shortBasisConst E n d : ℝ) ^ (6 * M) := by
  have hf : 0 < Core.numInfPlaces E := Fintype.card_pos
  unfold Space.shortBasisConst
  positivity

end AutomorphicForm

/-! ## Standard data -/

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
  exact AutomorphicForm.ramifiedShortSpanningBound_pos (E := D.E) (n := D.X 0)
    (Nat.mul_pos (NeZero.pos D.q₁) P.d_prime.pos)
    (by simpa only [D.card_X, D.n_apply_zero] using D.k_pos) D.f (D.k * D.f + D.f * D.a)

/-- The short-basis threshold is at most `exp D.errorUnit`. -/
lemma shortSpanningThreshold_le_exp_errorUnit {P : Parameters} (D : Data P) :
    D.shortSpanningThreshold ≤ D.errorUnit.exp := by
  have h_bound : 4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ D.errorUnit.exp :=
    Real.le_exp_of_log_le D.le_of_hasLogBound
  simpa [shortSpanningThreshold] using h_bound

end New.Data

end
