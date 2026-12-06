module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.ThetaFunction.SpaceTheta.StandardDataStability
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationAction

/-!
# Integral forms under normalized central translation

## Main definitions and results

If `z` is integral above the prime `ℓ`, then `Y.normalizedCentralOp z⁻¹`
preserves `LevelPlaces.LevelForm.IntegralForm j`.

## Notions from other files

`weylGauge` measures the integrality of values at the embedding `j`.
The character of the kernel has norm one on integral determinants.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields PadicHodge UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.LValueData

open Matrix Seesaw

variable {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)

variable [WeilData E]

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, and `T z = Y.normalizedCentralOp z`
the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf E Unit` times the value of the character
`Y.descentPair.charV` at `z`. Let `j : ℂ → ℂ_ℓ` be an embedding for a prime `ℓ`. If `z` is integral
at the places above `ℓ`, then `T z⁻¹` preserves the forms whose values are all integral at `j`
(`IntegralForm j`). -/
lemma normalizedCentralOp_inv_mem_integralForm {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicPlace ℓ)
    {z : Gf E Unit} (hz : z ∈ integralAbove Unit ℓ) {Ξ : Y.descentPair.FormV}
    (hΞ : Ξ ∈ LevelPlaces.LevelForm.IntegralForm j) :
    Y.normalizedCentralOp z⁻¹ Ξ ∈ LevelPlaces.LevelForm.IntegralForm j := by
  intro g
  let k : Gf E n := scalarFin n (U.det (by simp) z⁻¹)
  have hk : k ∈ integralAbove n ℓ := by
    -- The entries of `k` and `k⁻¹` are `0` or the entry of `z⁻¹`, resp. `z`.
    simp only [mem_localLevel, mem_intGL, ← map_inv, k] at hz ⊢
    simp_all [scalarFin, U.det, diagonal, apply_ite, Gf.atPlace, -map_inv]
  have h_norm : ‖ιₚ (Y.descentPair.charV.1 (detFin 1 z⁻¹) : ℂ)‖ = 1 :=
    Y.charV_hasWeight.norm_apply_detFin_eq_one (hg := inv_mem hz)
  have h_value : Y.normalizedCentralOp z⁻¹ Ξ g = (Y.descentPair.charV.1 (detFin 1 z⁻¹) : ℂ) • Ξ
    (g * k) := rfl
  calc weylGauge Y.descentPair.columnCount Y.descentPair.detExp g (Y.normalizedCentralOp z⁻¹ Ξ g)
      = weylGauge Y.descentPair.columnCount Y.descentPair.detExp g (Ξ (g * k)) := by
        rw [h_value, weylGauge_smul, h_norm, one_mul]
    _ = weylGauge Y.descentPair.columnCount Y.descentPair.detExp (g * k) (Ξ (g * k)) :=
        (weylGauge_mul_of_mem_integralAbove (hk := hk) ..).symm
    _ ≤ 1 := hΞ (g * k)

end ThetaLift.LValueData

end
