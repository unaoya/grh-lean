module

public import NumberTheory.ProductFormula.PrimePadicIso
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Normalized reciprocals of norms from test forms

## Relation to the literature

Source: undetermined. The finite estimate uses the rank-one projection identity
and separate pairing estimates at the two conjugate embeddings.
-/

open IsUltrametricDist ProductFormula

@[expose] public section



namespace ThetaLift

open Real Submodule

/-- The ratio of an algebraic part to the squared norm of a lift.
The former name `AdmissibleData.untwistedNormMultiplier` referred to the integral
algebraic part of the empty-row pair and the norm of the untwisted main lift. -/
noncomputable def algebraicPartDivNormSq {V : Type} [Norm V]
    (algebraicPart : ℂ) (φ : V) : ℂ :=
  algebraicPart / (‖φ‖ : ℂ) ^ 2

variable {V : Type} [NormedAddCommGroup V]

/-- Weight the inverse squared norm of a lift by an integral scalar and a
test coefficient with its complex conjugate. -/
noncomputable def testFormReciprocal (Q : ℕ) (A c : ℂ) (φ : V) : ℂ :=
  (Q : ℂ) * (A * (c * star c)) / (‖φ‖ : ℂ) ^ 2

/-- At modulus norm one the coefficient and its conjugate multiply the ratio of the
algebraic part to the squared norm. -/
lemma testFormReciprocal_one (A c : ℂ) (φ : V) :
    testFormReciprocal 1 A c φ = algebraicPartDivNormSq A φ * (c * star c) := by
  simp only [testFormReciprocal, algebraicPartDivNormSq, Nat.cast_one, one_mul, div_mul_eq_mul_div]

/-- The test-form reciprocal is nonzero when its scalar factors and its lift are nonzero. -/
lemma testFormReciprocal_ne_zero {Q : ℕ} {A c : ℂ} {φ : V}
    (hQ : Q ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) (hφ : φ ≠ 0) :
    testFormReciprocal Q A c φ ≠ 0 := by
  simp [testFormReciprocal, hQ, hA, hc, hφ]

variable [InnerProductSpace ℂ V]

/-- Bound the normalized reciprocal from pairings with two test forms. The
conjugate pairing estimates control the product of the test coefficients,
and the projection controls the inverse squared norm of the lift. -/
lemma norm_padic_testFormReciprocal_le (ι : PrimePadicIso)
    (Q : ℕ) (A c ζ : ℂ) (φ Ξ Ξ' : V) {β ρ x : ℝ}
    (hc : c ≠ 0) (hζ : ζ ≠ 0) (hA : ‖ι.iso A‖ ≤ 1)
    (h_left : ‖ι.iso (c * ζ)‖ * (ι.prime : ℝ) ^ (-x) ≤ ‖ι.iso (inner ℂ Ξ φ)‖)
    (h_right : ‖ι.iso (star c * ζ)‖ * (ι.prime : ℝ) ^ (-x) ≤ ‖ι.iso (inner ℂ φ Ξ')‖)
    (h_projection : ‖ι.iso (inner ℂ ((ℂ ∙ φ).starProjection Ξ)
      ((ℂ ∙ φ).starProjection Ξ'))‖ ≤ exp β)
    (h_ratio : ‖ι.iso ζ⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (testFormReciprocal Q A c φ)‖ ≤ exp (β + 2 * ρ + 2 * (x * log ι.prime)) := by
  let T : ℂ := inner ℂ Ξ φ * inner ℂ φ Ξ'
  have h_both : ‖ι.iso (c * star c * ζ ^ 2)‖ * ((ι.prime : ℝ) ^ (-x)) ^ 2 ≤ ‖ι.iso T‖ := by
    have h_mul := mul_le_mul h_left h_right (by positivity) (norm_nonneg _)
    simp only [T, map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    linarith
  have h_pos : 0 < ‖ι.iso T‖ := by
    have h_ne : ι.iso (c * star c * ζ ^ 2) ≠ 0 := by simp [hc, hζ]
    exact lt_of_lt_of_le (by have := ι.prime.prop.pos; positivity) h_both
  let B : ℂ := inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ')
  let P₀ : ℂ := (c * star c) * (ζ ^ 2 / T)
  have h_pair : ‖ι.iso P₀‖ ≤ exp (2 * (x * log ι.prime)) := by
    have h_exp : ((ι.prime : ℝ) ^ (-x)) ^ 2 = (exp (2 * (x * log ι.prime)))⁻¹ := by
      rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), ← exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    unfold P₀
    rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' h_pos, ← div_le_iff₀ (exp_pos _),
      div_eq_mul_inv, ← h_exp]
    exact h_both
  have hQ : ‖ι.iso (Q : ℂ)‖ ≤ 1 := by
    rw [map_natCast]
    exact norm_natCast_le_one ..
  have h_norm : B = T / (‖φ‖ : ℂ) ^ 2 := by
    unfold B T
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have hT : T ≠ 0 := fun h ↦ by simp [h] at h_pos
  have h_value : testFormReciprocal Q A c φ = (Q : ℂ) * A * B * ζ⁻¹ ^ 2 * P₀ := by
    rw [h_norm]
    unfold P₀ testFormReciprocal
    field_simp
  rw [h_value]
  calc
    _ = ‖ι.iso (Q : ℂ)‖ * ‖ι.iso A‖ * ‖ι.iso B‖ * ‖ι.iso ζ⁻¹‖ ^ 2 * ‖ι.iso P₀‖ := by
      simp only [map_mul, map_pow, norm_mul, norm_pow]
    _ ≤ 1 * 1 * exp β * (exp ρ) ^ 2 * exp (2 * (x * log ι.prime)) := by
      have h_proj : ‖ι.iso B‖ ≤ exp β := h_projection
      gcongr
    _ = _ := by simp only [one_mul, ← exp_nat_mul, ← exp_add, Nat.cast_ofNat]

end ThetaLift
