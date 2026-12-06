module

public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases

/-!
# Vacuum scale in the sharpness bound

## Relation to the literature

Source: undetermined. The factor is the integral vacuum value with the
level index and the local loss products in the sharpness estimate.
-/

open ClassField CyclotomicTower NumberFields UnitaryGroups Weil

@[expose] public section


namespace ThetaFunction

open Finset Fintype Nat Real

/-- The vacuum value at the finite point `y`, multiplied by the level factor and
the squares of the loss products at the infinite places. -/
noncomputable def sharpnessVacuumScale (P : Parameters) (s M h : ℕ) (l : P.Φ s → ℕ)
    (y : Fin 12 × Unit → 𝔸f (P.E s)) : ℂ :=
  (M ^ (card (P.Φ s) * 12) * ∏ τ : P.Φ s, lossProductAt h (l τ) ^ 2 : ℕ) *
    P.intVacuum (V₁₂ P s) (finVec y)

/-- The integer factor of the vacuum scale times the bound on the complex conjugates
of the integral vacuum value in twelve copies. -/
noncomputable def sharpnessVacuumConjugateBound (P : Parameters) (s M h : ℕ) (l : P.Φ s → ℕ) :
    ℝ :=
  ((M ^ (card (P.Φ s) * 12) * ∏ τ : P.Φ s, lossProductAt h (l τ) ^ 2 : ℕ) : ℝ) *
    exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card (Fin 12 × Unit)

/-- A bound on the combined exponents of the integral factor and the vacuum bound controls
the absolute values of the conjugates of the vacuum scale. -/
lemma sharpnessVacuumConjugateBound_le_exp
    (P : Parameters) (s M h : ℕ) [NeZero M] {l : P.Φ s → ℕ} {b B : ℝ}
    (hb : 0 < b) (hl : ∀ τ, (l τ : ℝ) ≤ 2 * b)
    (h_exponent :
      let f := Fintype.card (P.Φ s)
      12 * f * Real.log M + 2 * f * h * Real.log (2 * b + h) +
        12 * (P.constantBound * P.q₁ s ^ 2) ≤ B) :
    sharpnessVacuumConjugateBound P s M h l ≤ Real.exp B := by
  -- the vacuum and each loss product are bounded by exponentials; their exponents add up
  let f := Fintype.card (P.Φ s)
  let lossBase : ℝ := 2 * b + h
  have h_vac : exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card (Fin 12 × Unit) ≤
      exp (12 * (P.constantBound * P.q₁ s ^ 2)) := by
    have h_const : (P.vacuumBoundConst : ℝ) ≤ P.constantBound := by
      rw [Parameters.constantBound, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    grw [← exp_nat_mul, h_const]
    simp
  have h_loss (τ : P.Φ s) : (lossProductAt h (l τ) : ℝ) ≤ lossBase ^ h := by
    grw [lossProductAt, ascFactorial_le_pow_add, tsub_le_self, cast_pow, cast_add, hl τ]
  have h_int : ((M ^ (f * 12) * ∏ τ : P.Φ s, lossProductAt h (l τ) ^ 2 : ℕ) : ℝ) ≤
      exp (12 * f * Real.log M + 2 * f * h * Real.log lossBase) := by
    have h_lossBase_pos : 0 < lossBase := by positivity
    calc _ ≤ (M : ℝ) ^ (f * 12) * ∏ _τ : P.Φ s, (lossBase ^ h) ^ 2 := by
          push_cast
          grw [h_loss]
      _ = exp (Real.log M) ^ (f * 12) *
            (exp (Real.log lossBase) ^ h) ^ (2 * f) := by
          simp [exp_log, NeZero.pos M, h_lossBase_pos, ← pow_mul, mul_assoc, f]
      _ = _ := by
          simp only [← exp_nat_mul, ← exp_add]
          congr 1
          push_cast
          ring
  unfold sharpnessVacuumConjugateBound
  grw [h_int, h_vac, ← exp_add]
  exact exp_le_exp.2 h_exponent

end ThetaFunction

end
