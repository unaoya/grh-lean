module

public import AutomorphicTheory.ThetaLift.Weil.Lift

/-!
# Period pairing for a scaled theta lift and its transpose
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open MeasureTheory Space

variable {E n n' : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} {S : Space E n s} {T : Space E n' t}

/-- A common scalar on a theta lift and its transpose preserves their bilinear period identity. -/
lemma IsArrow.integral_mul_smul_formLift_swap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {e ε : GInf E s → ℂ} {e' ε' : GInf E t → ℂ} {K : ThetaKernel X S T} {v : X}
    (h : IsArrow K e e' v) (h_swap : IsArrow K.swap ε' ε v) (a : ℂ)
    (f : S.Form e) (z : T.Form ε') :
    ∫ g : G E t, z g * (a • formLift K e e' v) f g ∂T.quotMeasure =
      ∫ g : G E s, (a • formLift K.swap ε' ε v) z g * f g ∂S.quotMeasure := by
  calc
    _ = a * ∫ g : G E t, z g * formLift K e e' v f g ∂T.quotMeasure := by
      rw [← integral_const_mul]
      congr with g
      change z g * (a * formLift K e e' v f g) = a * (z g * formLift K e e' v f g)
      rw [mul_left_comm]
    _ = a * ∫ g : G E s, f g * formLift K.swap ε' ε v z g ∂S.quotMeasure := by
      rw [h.integral_mul_formLift_swap h_swap]
    _ = _ := by
      rw [← integral_const_mul]
      congr with g
      change a * (f g * formLift K.swap ε' ε v z g) = (a * formLift K.swap ε' ε v z g) * f g
      rw [mul_comm (f g), mul_assoc]

end ThetaLift

end
