module

public import New.UpperBound.ProjectedPoincare
public import New.UpperBound.Size.CompositeLiftSize
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.NumberTheory.PrimeSums.PrimeSumRemainder
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum

/-!
# Class count and coefficient bound for the projected Poincaré lift

The class count for the terminal level and the norm sum of the projection coefficients
give the factor used in the squared-norm estimate.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

open Real

/-- The divisor of the group-order bound controls its fourth power in the
class-number factor. -/
private lemma mul_groupOrder_pow_four_le_exp_of_dvd
    (classes order limit : ℕ) {classLog totalLog : ℝ}
    (h_limit : 0 < limit) (h_dvd : order ∣ limit)
    (h_classes : (classes : ℝ) ≤ exp classLog)
    (h_budget : exp classLog * exp (log limit) ^ 4 ≤ exp totalLog) :
    (classes : ℝ) * (order : ℝ) ^ 4 ≤ exp totalLog := by
  have h_order : (order : ℝ) ≤ exp (log limit) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd h_limit h_dvd)).trans (le_exp_log limit)
  exact (mul_le_mul h_classes (pow_le_pow_left₀ (Nat.cast_nonneg order) h_order 4)
    (by positivity) (exp_nonneg classLog)).trans h_budget

namespace New.Data

open Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-- The class count for the last level times the fourth power of the chosen group order. -/
def projectedPoincareClassFactor : ℝ :=
  (Nat.card (StdClasses (blockParabolicLevel (D.levelPlaces ClassField.TameChar.one).placeAt
    (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m))) : ℝ) * (Nat.card D.chosenGL : ℝ) ^ 4

lemma projectedPoincareClassFactor_pos : 0 < D.projectedPoincareClassFactor :=
  mul_pos (Nat.cast_pos.2 Nat.card_pos) (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)

/-! ## Standard data -/

/-- The class factor is at most the exponential of the numerical projection budget. -/
lemma projectedPoincareClassFactor_le_exp : D.projectedPoincareClassFactor ≤ exp (D.x ^ 99) := by
  -- The last level contains the principal level at `D.piM * D.piN`.
  have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces ClassField.TameChar.one).placeAt i).asIdeal := by
    obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
    exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
  have h_level : principalLevel (D.Y D.m) (D.piM * D.piN) ≤
      blockParabolicLevel (D.levelPlaces ClassField.TameChar.one).placeAt
        (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m) :=
    principalLevel_le_levelOf h_mem
  have h_classes := D.card_stdClasses_le_exp h_level (D.card_Y_le le_rfl)
  exact mul_groupOrder_pow_four_le_exp_of_dvd _ _ D.chosenGroupOrder (NeZero.pos _)
    (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound)
    h_classes (D.le_of_hasLogBound D.lt_of_hasLogBound)


end New.Data

end
