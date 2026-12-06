module

public import MainProof.Data.Sizes.ScaleAndTowerBounds

/-!
# The residue character order bound

The auxiliary order `q₂` is bounded in terms of the logarithm of the largest scale.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- The number `q₂ = (q₀ d) ^ (s + 6)` with `s = D.towerExp`, which is the order of the residue
characters `D.chiMLocal w` at the chosen places, is at most `exp (log b / 9)`, where
`log b = D.logB`. -/
instance : D.HasLogUpper (P.q₂ D.towerExp) (D.logB / 9) := by
  -- `q₂` is at most a fixed power of `x`, and `log x ≤ log x₁` is negligible against `log b`.
  have h_scale : D.logX ≤ D.logX₁ := by grind [D.scale_inequalities]
  have h_pow : D.x ^ (33 * (P.q₀ * P.d)) ≤ exp (D.logB / 9) := by
    rw [← exp_nat_mul, exp_le_exp]
    calc _ ≤ (33 * (P.q₀ * P.d) : ℕ) * D.logX₁ := by gcongr
      _ ≤ D.logB / 9 := D.le_of_hasLogBound
  exact hasLogUpper_of_le_of_nonneg (D.q₂_le.trans h_pow) (Nat.cast_nonneg _)

end AdmissibleData

end
