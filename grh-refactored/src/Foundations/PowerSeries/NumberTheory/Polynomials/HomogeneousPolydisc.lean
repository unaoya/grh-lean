module

public import Foundations.PowerSeries.NumberTheory.Polynomials.HomogeneousScaling
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Bounds for homogeneous polynomials on larger polydiscs

A degree-`d` homogeneous polynomial bounded by `B` on a polydisc of radius `ρ` is
bounded by `B * t ^ d` on the polydisc of radius `t * ρ`. The coordinates and values
may both be measured after applying a complex field automorphism.

## Main definitions and results

* `MvPolynomial.IsHomogeneous.norm_map_eval_le_of_polydisc` gives the bound
  `‖σ (Q.eval z)‖ ≤ B * t ^ d`.

Notions from other files:

* `ThetaLift.isHomogeneous_iff_aeval_smul_X` gives the scalar dilation formula for `Q`.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace MvPolynomial.IsHomogeneous

/-- Growth of a homogeneous polynomial `Q` of degree `d` under an automorphism `σ` of `ℂ`: a bound
`B` for `‖σ (Q z)‖` on the polydisc `‖σ (z i)‖ ≤ ρ` gives the bound `B * t ^ d` on the polydisc
`‖σ (z i)‖ ≤ t * ρ`. -/
lemma norm_map_eval_le_of_polydisc {ι : Type*} {Q : MvPolynomial ι ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ) {ρ B : ℝ}
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B) {t : ℝ} (ht : 0 < t)
    {z : ι → ℂ} (hz : ∀ i : ι, ‖σ (z i)‖ ≤ t * ρ) :
    ‖σ (Q.eval z)‖ ≤ B * t ^ d := by
  -- Scale `z` by `u = σ⁻¹ (t⁻¹)`: this divides `σ z` by `t` and `σ (Q z)` by `t ^ d`.
  let u : ℂ := σ.symm (t : ℂ)⁻¹
  have h_eval : Q.eval (fun i ↦ u * z i) = u ^ d * Q.eval z := by
    simpa [aeval_bind₁, aeval_eq_eval, -coe_aeval_eq_eval] using
      congrArg (MvPolynomial.aeval z) (ThetaLift.isHomogeneous_iff_aeval_smul_X.1 hQ u (by simp [u, ht.ne']))
  have h_scaled : ‖σ (Q.eval fun i ↦ u * z i)‖ ≤ B :=
    hB _ fun i ↦ by simpa [u, abs_of_pos ht, inv_mul_le_iff₀ ht] using hz i
  rw [h_eval] at h_scaled
  simpa [u, abs_of_pos ht, inv_mul_le_iff₀ (pow_pos ht d), mul_comm B] using h_scaled

end MvPolynomial.IsHomogeneous
