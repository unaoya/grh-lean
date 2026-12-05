module

public import New.AutomorphicForm.SourceForms.RamificationProjection

/-!
# Dimensions of the ramified source forms
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace LinearMap

open Module

/-- A bound on the fraction of the dimension in the kernel gives the complementary
lower bound on the dimension of the range. -/
lemma mul_finrank_le_finrank_range_of_finrank_ker_le
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) (loss : ℝ)
    (h_ker : (finrank ℂ T.ker : ℝ) ≤ loss * finrank ℂ V) :
    (1 - loss) * finrank ℂ V ≤ finrank ℂ T.range := by
  have h_rank : (finrank ℂ T.range : ℝ) + finrank ℂ T.ker = finrank ℂ V := by
    exact_mod_cast T.finrank_range_add_finrank_ker
  linarith

/-- If the kernel loses at most the sum of finitely many dimension proportions,
a common bound on the proportions gives a lower bound on the rank. -/
lemma mul_finrank_le_finrank_range_of_finrank_ker_le_sum
    {V W I : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) (s : Finset I)
    (loss : I → ℝ) (bound : ℝ) (h_loss : ∀ i ∈ s, loss i ≤ bound)
    (h_ker : (finrank ℂ T.ker : ℝ) ≤ (∑ i ∈ s, loss i) * finrank ℂ V) :
    (1 - s.card * bound) * finrank ℂ V ≤ finrank ℂ T.range := by
  refine T.mul_finrank_le_finrank_range_of_finrank_ker_le _ ?_
  refine h_ker.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _i ∈ s, bound := Finset.sum_le_sum h_loss
    _ = _ := by simp [nsmul_eq_mul]

end LinearMap

/-! ## Standard data -/

namespace New.Data

open Finset Module

/-- The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all
source forms, where `f` is the number of infinite places of `E`. -/
lemma le_finrank_ramifiedSourceForm {P : Parameters} (D : Data P) :
    (1 - D.f / (D.N - 1 : ℝ)) * finrank ℂ D.SourceForm ≤ finrank ℂ D.RamifiedSourceForm := by
  have h_card : D.piNPlaces.card = D.f :=
    card_placesDividingLevelGenerator (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  rw [ramifiedSourceForm_eq_range]
  simpa [h_card, div_eq_mul_inv] using
    (D.ramifyingOp univ).mul_finrank_le_finrank_range_of_finrank_ker_le_sum univ
      (fun w ↦ (D.scalingRelIndex w : ℝ)⁻¹) (D.N - 1 : ℝ)⁻¹
      (fun w _ ↦ D.inv_scalingRelIndex_le_inv_N_sub_one w)
      (D.finrank_ker_ramifyingOp_le_sum univ)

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
