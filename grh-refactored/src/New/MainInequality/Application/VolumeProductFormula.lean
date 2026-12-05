module

public import New.LowerBound.TheoremC
public import NumberTheory.ProductFormula.TwistedLattice.ShortFamilyBound

/-!
# Applying the product formula to a family of target forms

Complete the family from the upper bound to a basis using the auxiliary forms
of Theorem C. Apply the product formula to its Gram determinant at the trivial
twist multiplied by the normalized reciprocal of the chain volume.

## Relation to the literature

Source: undetermined. The global estimate follows from the product formula
applied to the normalized Gram determinant.
-/

open AutomorphicForm CyclotomicTower MatrixAlgebra ProductFormula
open AutomorphicForm.LevelPlaces.LevelForm

@[expose] public section

namespace New.Data

open Finset Matrix Module Real

variable {P : Parameters} {D : Data P}

private lemma prime_rpow_div_log_eq_exp (p : ℕ) (hp : p.Prime) (x : ℝ) :
    (p : ℝ) ^ (x / log p) = exp x := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  rw [rpow_def_of_pos hp_pos, mul_comm (log _), div_mul_cancel₀ _ hlog.ne']

private lemma sum_div_log_mul_log (f : ℕ → ℝ) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    ∑ p ∈ U, f p / log p * log p = ∑ p ∈ U, f p := by
  refine sum_congr rfl fun p hp ↦ ?_
  have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (hU p hp).one_lt)
  exact div_mul_cancel₀ _ hlog.ne'

/-- Apply the short-family lattice bound with the normalized chain reciprocal
and the auxiliary forms of Theorem C. The loss from the volume is the sum of the
archimedean and primewise bounds. -/
theorem mul_totalRemainder_le_of_short_target_family
    (h_target : finrank ℂ D.TargetForm ≠ 0)
    {n : ℕ} {y : Fin n → D.TargetForm} {G Ghat ε δ : ℝ}
    (hy : LinearIndependent ℂ y)
    (hy_short : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), D.targetLattice.normSqAt (y i) σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder + 2 * G + ε))
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {J : (ClassField.MFoldTwist D.E (D.M * D.N) D.m) → Nat.Primes → Type} [∀ ϑ p, Fintype (J ϑ p)]
    (coords : ∀ ϑ p, D.targetLattice.Space ϑ →ₗ[ℂ] J ϑ p → ℂ)
    (h_coords : ∀ (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)), Nat.Coprime ι.prime ϑ.normQ →
      coordinateLattice ι (coords ϑ ι.prime) = D.targetLattice.lattice ϑ ι)
    (he : ∀ (ι : PrimePadicIso) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)), Nat.Coprime ι.prime ϑ.normQ →
      (D.targetIndexNorm ι ϑ (coords ϑ ι.prime) y : ℝ) ≤
        ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ -(n * Ghat) + δ) :
    n * (D.m * D.totalRemainder) ≤ n * ε + 2 * n * (G - Ghat) + 2 * δ +
      D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound) +
      ((D.targetDim : ℝ) - n) * (ThetaLift.auxiliaryFormLogNormSqBound D.x D.b + ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁) := by
  obtain ⟨θ, hθ⟩ := exists_isRegularFamily D
  obtain ⟨F, hF, hF_ne, hF_arch, hF_loc⟩ := exists_normalizedChainVolume_at_goodTwists h_target hθ
  obtain ⟨γ, hγ_ne, h_span, hγ_loc⟩ :=
    exists_spanningAuxiliaryForms_at_goodTwists hθ.toHasCoprimeModuliAndInverseRatioBounds
  let archBound :=
    ThetaLift.chainReciprocalArchLogBound D.m D.targetDim
      (3 * (D.f * D.m * D.b * D.logB ^ 2))
      (D.k * (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
        2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)))
  let archError : ℝ := archBound + D.targetDim * D.mainAmount
  let volumeError : ℝ := D.targetDim *
    (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound)
  let finiteError : ℝ := volumeError - archError
  let localBound (p : ℕ) :=
    ThetaLift.chainReciprocalLocalLogBound D.targetDim D.m D.t (D.regularRatioLogBound p)
      (ThetaLift.liftReciprocalLocalLogBound D.targetDim D.r D.k D.m
        (D.regularProjectionLogBound p) (D.mainPairProjectionPairingLogBound p) (D.regularRatioLogBound p)
        ((ThetaFunction.localPrimeSumTotal P.d p (fun e ↦ D.placeOfInt (-p ^ e)) D.weight) * log p))
  have h_arch_exponent : -(D.targetDim * D.mainAmount) + archError = archBound := by
    dsimp only [archError]
    ring
  have h_arch (σ : ℂ ≃+* ℂ) : ‖σ (F 1)‖ ≤ exp (-(D.targetDim * D.mainAmount) + archError) := by
    rw [h_arch_exponent]
    exact hF_arch σ
  have h_bound := D.targetLattice.mul_remainder_le_of_short_family (M := D.mainAmount)
    (A := finiteError) (C := ThetaLift.auxiliaryScalarInverseNormSqLogBound D.m D.t D.x₁)
    (a := fun p ↦ localBound p / log p)
    (c := fun p ↦ auxiliaryScalarInverseLocalLogBound D p / log p) (γ := γ)
    (injective_lift_targetLattice 1) hy S hS hF hF_ne h_arch θ (fun ι ↦ by
      refine ⟨(hF_loc ι).1, ?_⟩
      rw [prime_rpow_div_log_eq_exp _ ι.prime.prop]
      exact (hF_loc ι).2)
    (fun U hU _ ↦ by
      rw [sum_div_log_mul_log _ U hU]
      dsimp only [finiteError, volumeError, archError, archBound, localBound]
      linarith only [chainReciprocalLogBound_add_sum_le (D := D) U hU])
    hy_short coords h_coords he he_sum h_span
    (fun z hz σ ↦ (normSqAt_targetLattice z σ).trans_le (hz.2 σ))
    (fun z hz ι ϑ hϑ ↦ hz.1 ι ϑ hϑ)
    (fun ι ↦ hγ_ne (θ ι)) (fun ι ↦ by
      rw [prime_rpow_div_log_eq_exp _ ι.prime.prop]
      exact hγ_loc ι)
    (fun U hU _ ↦ by
      rw [sum_div_log_mul_log _ U hU]
      exact sum_auxiliaryScalarInverseLocalLogBound_le U hU) D.mainAmount_nonneg
  dsimp only [finiteError] at h_bound
  linarith only [h_bound]

end New.Data
