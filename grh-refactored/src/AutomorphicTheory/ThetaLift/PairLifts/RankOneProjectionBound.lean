module

public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationFalseLifts
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationIntegral

/-!
# Projection denominators for lifts from U(1)

## Main definitions and results

For integral test forms, the norm of the pairing of their projections onto
`ℂ ∙ Y.pairLift` is at most `exp (β + v_ℓ(h) * log ℓ)`, where
`h = Nat.card (StdClasses Y.chosenLevel)` and `exp β` bounds the denominator
of the projection at the given embedding.

## Notions from other files

`DenominatorLe` specifies the bound for the projection denominator.
Normalized central translations fix `Y.pairLift` and preserve integrality;
summing over classes gives the test form used on the lift line.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace ThetaLift.Selmer.DenominatorLe
end ThetaLift.Selmer.DenominatorLe

@[expose] public section


open Exchange

open FiniteGL

noncomputable section

namespace ThetaLift

open Matrix Submodule Real Weil.Seesaw ThetaLift.LValueData

variable {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)

variable [WeilData E]

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer ThetaLift.Selmer ThetaLift.Selmer.DenominatorLe in
open scoped Classical in
/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)` and lift `φ = Y.pairLift`, let `ℓ`
be a prime and `ι : ℂ ≃ ℚ̄_ℓ`. Let the projection to the line `ℂ φ` have denominator at most `exp β`
at `ι` (`DenominatorLe`): an operator on the line, of determinant at least `exp (-β)` in norm, makes
integral the projection of every integral form that is orthogonal to the false lifts. Let all
stabilisers of `U(1)` at the chosen level be trivial. Let `Ξ`, `Ξ'` be integral above `ℓ` and
orthogonal to the false lifts in the kernel of the descent (`IsTestForm`). Then the class number of
`U(1)` at that level times the inner product of `Ξ` with the projection of `Ξ'` to the line has norm
at most `exp β` under `ι`. -/
private lemma _root_.ThetaLift.Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le
    {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : ℂ ≃+* PadicAlgCl ℓ} {β : ℝ}
    (h_denom : DenominatorLe ι Y.descentPair
      (tupleIdem Unit fun _ : Y.descentPair.ChosenIndex ↦ Polynomial.X - 1) (ℂ ∙ Y.pairLift) β)
    (h_aut : ∀ g : Gf E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {Ξ Ξ' : Y.descentPair.FormV} (hΞ : Y.descentPair.IsTestForm ℓ Ξ)
      (hΞ' : Y.descentPair.IsTestForm ℓ Ξ') :
    ‖ι (Nat.card (StdClasses Y.chosenLevel) *
      inner ℂ Ξ ((ℂ ∙ Y.pairLift).starProjection Ξ'))‖ ≤ exp β := by
  -- Apply the bound on the line to `Ξ` and to the sum `Ξ''` of the twisted translates of `Ξ'` by
  -- the inverses of scalars `s c`, one for each class of `U(1)`. The twisted translations fix
  -- `Y.pairLift`, so its pairing with `Ξ''` is the class number times its pairing with `Ξ'`.
  by_cases h_zero : Y.pairLift = 0
  · simp [h_zero, exp_nonneg]
  obtain ⟨s, hs_mk, hs_int⟩ : ∃ s : StdClasses Y.chosenLevel → Gf E Unit,
      (∀ c, DoubleCoset.mk (stdSpace E Unit).Γf Y.chosenLevel (s c) = c) ∧
        ∀ c, s c ∈ integralAbove Unit ℓ :=
    exists_reps_integralAbove (K := Y.chosenLevel) ℓ
  obtain ⟨hΞ_int, -⟩ := hΞ
  obtain ⟨hΞ'_int, hΞ'_test⟩ := hΞ'
  let Ξ'' : Y.descentPair.FormV := ∑ c, Y.normalizedCentralOp (s c)⁻¹ Ξ'
  have h_int (j : PadicPlace ℓ) : Ξ'' ∈ LevelPlaces.LevelForm.IntegralForm j :=
    sum_mem fun c _ ↦ Y.normalizedCentralOp_inv_mem_integralForm j (hs_int c) (hΞ'_int j)
  have h_test : Y.descentPair.IsOrthogonalToFalseLifts (tupleIdem Unit fun _ ↦ Polynomial.X - 1)
      (ℂ ∙ Y.pairLift)ᗮ Ξ'' :=
    Y.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv h_aut hs_mk hΞ'_test
  have h_proj : (ℂ ∙ Y.pairLift).starProjection Ξ'' =
      (Nat.card (StdClasses Y.chosenLevel) : ℂ) • (ℂ ∙ Y.pairLift).starProjection Ξ' := by
    simp [Ξ'', inner_sum, inner_normalizedCentralOp, normalizedCentralOp_pairLift,
      starProjection_singleton ℂ, smul_smul, mul_div_assoc]
  -- On a line the operator `Λ` that clears the denominators is a number `μ`, its determinant.
  obtain ⟨Λ, ⟨h_det, -⟩, h_pair⟩ := h_denom
  have h_rank : Module.finrank ℂ (ℂ ∙ Y.pairLift) = 1 := finrank_span_singleton h_zero
  obtain ⟨μ, rfl⟩ : ∃ μ : ℂ, Λ = μ • LinearMap.id :=
    (Λ.existsUnique_eq_smul_id_of_finrank_eq_one h_rank).exists
  have hμ : exp (-β) ≤ ‖ι μ‖ := by simpa [h_rank] using h_det
  have h_one : ‖ι μ‖ * ‖ι (inner ℂ Ξ ((ℂ ∙ Y.pairLift).starProjection Ξ''))‖ ≤ 1 := by
    simpa [inner_smul_right] using h_pair Ξ'' (h_int _) h_test Ξ hΞ_int
  grw [← hμ] at h_one
  rwa [Real.exp_neg, inv_mul_le_iff₀ (exp_pos β), mul_one, h_proj, inner_smul_right] at h_one

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer ThetaLift.Selmer ThetaLift.Selmer.DenominatorLe in
open scoped Classical in
/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)` and lift `φ = Y.pairLift`, let `ℓ`
be a prime and `ι : ℂ ≃ ℚ̄_ℓ`. Let the projection to the line `ℂ φ` have denominator at most `exp β`
at `ι` (`DenominatorLe`): an operator on the line, of determinant at least `exp (-β)` in norm, makes
integral the projection of every integral form that is orthogonal to the false lifts. Let all
stabilisers of `U(1)` at the chosen level be trivial. Let `Ξ`, `Ξ'` be integral above `ℓ` and
orthogonal to the false lifts in the kernel of the descent (`IsTestForm`). Then the inner product of
their projections to the line has norm under `ι` at most `exp β` times the `ℓ`-part of the class
number of `U(1)` at that level. -/
lemma _root_.ThetaLift.Selmer.DenominatorLe.norm_inner_starProjection_le {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : ℂ ≃+* PadicAlgCl ℓ} {β : ℝ}
    (h_denom : DenominatorLe ι Y.descentPair
      (tupleIdem Unit fun _ : Y.descentPair.ChosenIndex ↦ Polynomial.X - 1) (ℂ ∙ Y.pairLift) β)
    (h_aut : ∀ g : Gf E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {Ξ Ξ' : Y.descentPair.FormV} (hΞ : Y.descentPair.IsTestForm ℓ Ξ)
      (hΞ' : Y.descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ Y.pairLift).starProjection Ξ) ((ℂ ∙ Y.pairLift).starProjection Ξ'))‖ ≤
      exp (β + padicValNat ℓ (Nat.card (StdClasses Y.chosenLevel)) * log ℓ) := by
  set N : ℕ := Nat.card (StdClasses Y.chosenLevel)
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (Fact.out : ℓ.Prime).pos
  have h_norm : ‖ι N‖ = (ℓ : ℝ)⁻¹ ^ padicValNat ℓ N := by
    rw [← norm_natCast_eq_inv_pow_padicValNat Nat.card_pos.ne', map_natCast,
      ← PadicComplex.norm_extends ℓ]
    exact congrArg norm (map_natCast (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) N)
  have h_bound : ‖ι (N * inner ℂ Ξ ((ℂ ∙ Y.pairLift).starProjection Ξ'))‖ ≤ exp β :=
    h_denom.norm_card_mul_inner_starProjection_le Y h_aut hΞ hΞ'
  rw [map_mul, norm_mul, h_norm, inv_pow, inv_mul_le_iff₀ (by positivity)] at h_bound
  rwa [inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.2 (starProjection_apply_mem _ Ξ'), exp_add, exp_nat_mul,
    exp_log hℓ, mul_comm]

end ThetaLift

end
