module

public import New.AutomorphicForm.SourceForms.RamificationProjection

/-!
# Dimensions of the ramified source forms
-/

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
  have h_rank : (finrank ℂ D.RamifiedSourceForm + finrank ℂ (D.ramifyingOp univ).ker : ℝ) =
      finrank ℂ D.SourceForm := by
    rw [ramifiedSourceForm_eq_range, ← Nat.cast_add, LinearMap.finrank_range_add_finrank_ker]
  have h_ker : finrank ℂ (D.ramifyingOp univ).ker ≤
      D.f / (D.N - 1 : ℝ) * finrank ℂ D.SourceForm := by
    simpa [card_piNPlaces, div_eq_mul_inv, mul_assoc] using D.finrank_ker_ramifyingOp_le univ
  linarith

/-- The proportion `f / (N - 1)` is at most `b⁻⁸`, because `f ≤ b` and `b⁹ + 1 ≤ N`. -/
lemma f_div_N_sub_one_le {P : Parameters} (D : Data P) : D.f / (D.N - 1 : ℝ) ≤ (D.b ^ 8)⁻¹ := by
  have hb : 0 < D.b := HasLogBound.pos D
  have hf : D.f ≤ D.b := D.le_of_hasLogBound
  have hN : D.b ^ 9 ≤ D.N - 1 := le_sub_iff_add_le.2 D.le_of_hasLogBound
  calc D.f / (D.N - 1 : ℝ) ≤ D.b / D.b ^ 9 := by gcongr
    _ = (D.b ^ 8)⁻¹ := by field

section

variable {P : Parameters} (D : Data P)

/-- The ramified source forms `D.RamifiedSourceForm` have at least half the dimension over `ℂ` of
all source forms `D.SourceForm`: `finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.RamifiedSourceForm`. -/
lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.RamifiedSourceForm := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.RamifiedSourceForm := by
    grw [← h_small, D.le_finrank_ramifiedSourceForm]
  rify
  linarith

end

end New.Data

end
