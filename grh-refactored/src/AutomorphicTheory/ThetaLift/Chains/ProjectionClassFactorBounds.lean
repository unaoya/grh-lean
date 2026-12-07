module

public import AutomorphicTheory.ThetaLift.Chains.AuxiliaryLiftSpanning
public import AutomorphicTheory.ThetaLift.LowerRow.GoodProjectionLifts

/-! # Class-sum bounds for a central projection -/

open AutomorphicForm MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace ThetaLift

open Finset in
/-- The class-sum cost of a central projection is bounded by the number of classes and the fourth power of the group order. -/
lemma scaledCentralProjectionClassFactor_le_card_mul_card_pow
    {E n H : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Group H] [Fintype H] (ε : MonoidAlgebra ℂ H)
    (level : Subgroup (Gf E n)) (σ : ℂ ≃+* ℂ)
    (h_proj : IsCentralProj ε) :
    scaledCentralProjectionClassFactor ε level σ ≤
      Nat.card (StdClasses level) * (Nat.card H : ℝ) ^ 4 := by
  have h_coeff := h_proj.sum_norm_map_coeff_le_card σ Finset.univ
  have h_sum : (∑ i : H, ‖σ (Nat.card H * ε.coeff i)‖) ≤ (Nat.card H : ℝ) ^ 2 := by
    simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← Finset.mul_sum, pow_two]
    exact mul_le_mul_of_nonneg_left h_coeff (Nat.cast_nonneg _)
  unfold scaledCentralProjectionClassFactor
  calc
    _ ≤ Nat.card (StdClasses level) * ((Nat.card H : ℝ) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

end ThetaLift

end
