module

public import MainProof.Data.LevelPrimeLiftLoss

/-!
# Contribution of the level prime to the standard loss budget

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower NumberFields

@[expose] public section

open ThetaFunction

open Selmer

noncomputable section

namespace AdmissibleData

open Nat Finset Real

variable {P : Parameters} (D : AdmissibleData P)

open scoped Classical in
/-- In the prime sum, the level-prime term is bounded using the scales of the two exponent sums. -/
lemma levelPrimeLoss_mul_log_le :
    D.levelPrimeLoss * Real.log D.N ≤ 2 * D.m * D.f * D.b * Real.log D.N := by
  have h_rank (j : ℕ) (hj : j < D.m) : ((2 * (D.n (j + 1) * D.n j) : ℕ) : ℝ) ≤ D.b := by
    push_cast
    grw [D.n_mono hj, D.n_mono hj.le]
    exact D.le_of_hasLogBound
  have h_direct := ThetaFunction.directLiftExponentSum_le D.m D.f D.n h_rank
  calc
    _ ≤ (D.m * D.f * D.b + ThetaFunction.directLiftExponentSum D.m D.f D.n) * Real.log D.N := by
      simpa [levelPrimeLoss, gluedLiftExponent, gluedPairLiftWeightSum, D.cast_natB] using
        ThetaFunction.gluedAndDirectLiftLoss_mul_log_le D.m (D.ϱ + 1) D.N D.natB D.n D.liftWeight
          (fun (ι : PadicPlace D.N) (τ : D.Φ) ↦ let : PadicPlace D.N := ι; star (inducedPlace τ) ∈ D.piNPlaces)
          (by have := D.m_eq_two_mul_varrho_add_two; omega)
          (fun j hj τ ↦ by rw [D.cast_natB]; exact D.liftWeight_le_two_mul_b (by omega) τ)
    _ ≤ (D.m * D.f * D.b + D.m * D.f * D.b) * Real.log D.N :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl h_direct) (Real.log_natCast_nonneg _)
    _ = _ := by ring


end AdmissibleData

end
