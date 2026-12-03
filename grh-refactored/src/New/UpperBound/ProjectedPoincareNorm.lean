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

namespace New.Data

open Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-- The class count for the last level times the fourth power of the chosen group order. -/
def projectedPoincareClassFactor : ℝ :=
  (Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) : ℝ) * (Nat.card D.chosenGL : ℝ) ^ 4

lemma projectedPoincareClassFactor_pos : 0 < D.projectedPoincareClassFactor :=
  mul_pos (Nat.cast_pos.2 Nat.card_pos) (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)

/-- The class factor is at most the exponential of the numerical projection budget. -/
lemma projectedPoincareClassFactor_le_exp : D.projectedPoincareClassFactor ≤ exp (D.x ^ 99) := by
  -- The last level contains the principal level at `D.piM * D.piN`.
  have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces TameChar.one).placeAt i).asIdeal := by
    obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
    exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
  have h_level : principalLevel (D.Y D.m) (D.piM * D.piN) ≤
      lastLevel (D := D) TameChar.one := principalLevel_le_levelOf h_mem
  have h_classes := D.card_stdClasses_le_exp h_level (D.card_Y_le le_rfl)
  -- The order of the chosen group divides `D.chosenGroupOrder`.
  have h_group : exp (D.x ^ 30) * (Nat.card D.chosenGL : ℝ) ^ 4 ≤ exp (D.x ^ 99) := by
    grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
      le_exp_log D.chosenGroupOrder]
    exact D.le_of_hasLogBound D.lt_of_hasLogBound
  exact (mul_le_mul_of_nonneg_right h_classes (by positivity)).trans h_group


end New.Data

end
