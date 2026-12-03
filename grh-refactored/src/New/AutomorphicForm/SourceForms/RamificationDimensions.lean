module

public import New.AutomorphicForm.SourceForms.RamificationProjection

/-!
# Dimensions of the ramified source forms
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Finset Module

/-- The ramified subspace loses at most the sum of the reciprocals of the actual relative
indices of the scalar enlargements. -/
lemma le_finrank_ramifiedSourceForm_of_scalingIndices {P : Parameters} (D : Data P) :
    (1 - ∑ w : D.piNPlaces, (D.scalingRelIndex w : ℝ)⁻¹) * finrank ℂ D.SourceForm ≤
      finrank ℂ D.RamifiedSourceForm := by
  have h_rank : (finrank ℂ D.RamifiedSourceForm + finrank ℂ (D.ramifyingOp univ).ker : ℝ) =
      finrank ℂ D.SourceForm := by
    rw [ramifiedSourceForm_eq_range, ← Nat.cast_add, LinearMap.finrank_range_add_finrank_ker]
  have h_ker := D.finrank_ker_ramifyingOp_le_sum univ
  linarith

/-- The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all
source forms, where `f` is the number of infinite places of `E`. -/
lemma le_finrank_ramifiedSourceForm {P : Parameters} (D : Data P) :
    (1 - D.f / (D.N - 1 : ℝ)) * finrank ℂ D.SourceForm ≤ finrank ℂ D.RamifiedSourceForm := by
  have h_card : D.piNPlaces.card = D.f :=
    card_placesDividingLevelGenerator D.N_modEq_one D.piN_mul_star
  have h_sum : ∑ w : D.piNPlaces, (D.scalingRelIndex w : ℝ)⁻¹ ≤ D.f / (D.N - 1) := calc
    _ ≤ ∑ _ : D.piNPlaces, (D.N - 1 : ℝ)⁻¹ :=
      sum_le_sum fun w _ ↦ D.inv_scalingRelIndex_le_inv_N_sub_one w
    _ = _ := by simp [sum_const, nsmul_eq_mul, h_card, div_eq_mul_inv]
  calc
    _ ≤ (1 - ∑ w : D.piNPlaces, (D.scalingRelIndex w : ℝ)⁻¹) * finrank ℂ D.SourceForm :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left h_sum 1) (Nat.cast_nonneg _)
    _ ≤ _ := D.le_finrank_ramifiedSourceForm_of_scalingIndices

/-- The proportion `f / (N - 1)` is at most `b⁻⁸`, because `f ≤ b` and `b⁹ + 1 ≤ N`. -/
lemma f_div_N_sub_one_le {P : Parameters} (D : Data P) : D.f / (D.N - 1 : ℝ) ≤ (D.b ^ 8)⁻¹ := by
  have hb : 0 < D.b := HasLogBound.pos D
  have hf : D.f ≤ D.b := D.le_of_hasLogBound
  have hN : D.b ^ 9 ≤ D.N - 1 := le_sub_iff_add_le.2 D.le_of_hasLogBound
  calc D.f / (D.N - 1 : ℝ) ≤ D.b / D.b ^ 9 := by gcongr
    _ = (D.b ^ 8)⁻¹ := by field

section

variable {P : Parameters} (D : Data P)

end

end New.Data

end
