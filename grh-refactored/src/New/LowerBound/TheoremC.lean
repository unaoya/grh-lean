module

public import New.LowerBound.AuxiliaryFormSpanning
public import New.LowerBound.ChainDeterminantHeight
public import New.LowerBound.RegularFamily
public import New.LowerBound.AuxiliaryForms.SpanningForms
public import New.LowerBound.LiftDeterminantHeight
public import New.ThetaLift.LowerRow.TargetLattice
public import New.LowerBound.ChainDeterminants.TargetLatticeVolume
public import New.LowerBound.ChainDeterminants.RallisProductDeterminant
public import New.ThetaLift.LowerRow.RowChainLift
public import New.ProductFormula.ProductFormula
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.ThetaLift.LowerRow.RowChain
public import New.NumberTheory.Size.PrimeSumRemainder

/-!
# Theorem C: a lower bound for covolume and signed index

Theorem C (`New.Data.integral_forms_long_of_signedIndexAtLe`) bounds the covolume plus twice the
signed index of a family that spans almost all of the target. The bound follows from
`New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe` with four inputs:
auxiliary forms that complete a family to a basis, a family of twists `ξ_ι`, the injectivity of the
lifts `Θ_ξ`, and the height of `Z(1) / Z(ξ_ι)`.

In comments, `d` is the dimension `D.targetDim` of the target `D.TargetForm`, the space of good
forms on `Y₀ = D.spaceY 0`. The letters `x, x₁, b, a, m, k, t, f` are the numbers `D.x`, `D.x₁`, …
of the data `D`; inequalities between them come from `New.Data.le_of_hasLogBound`.

Notions from other files:
* `D.targetLattice`: the target forms as a twisted lattice, with the lifts `Θ_ξ = D.Θ ξ` indexed by
  the `m`-fold twists `ξ`; the modulus `Q(ξ)` has norm `ξ.normQ`.
* `D.chainDeterminant ξ` is `Z(ξ) = det (Θ_ξ* Θ_ξ)`, and `D.liftDeterminant ξ j` is `Z_j(ξ ^ j)`,
  the same determinant for the `j`-th single lift.
* `HeightLe c y`: the family `y` of complex numbers, one for each pair `ι` of a prime `p` and an
  isomorphism `ℂ ≃ ℚ̄_p` (`PrimePadicIso`), has height at most `c`.
* `D.HasCoprimeModuliAndInverseRatioBounds θ`: the `m`-fold twists `ξ_ι = θ ι` have `Nm Q(ξ_ι)` prime to the prime of `ι`
  and inverse ratios of Hecke values of height at most `x₁`.
-/

@[expose] public section

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {P : Parameters} {D : Data P}

/-! ### The lower bound -/

/-- Theorem C with a signed local index. The prime-weighted bounds for the carrying matrices
sum to at most `δ` on finite sets of primes containing `S`. The lower bound for `c + 2 δ`
includes the individual lift determinant errors, the scalar in the chain determinant and
the norm and denominator bounds of the forms that complete the family to a basis.
In the former version `integral_forms_long`, the word “long” meant that the covolume and twice
the index have a lower bound. -/
theorem integral_forms_long_of_signedIndexAtLe {n : ℕ} {y : Fin n → D.TargetForm} {δ c : ℝ}
    (hy : LinearIndependent ℂ y)
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (he : ∀ ι : PrimePadicIso, D.targetLattice.SignedIndexAtLe ι y (e ι.prime))
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ δ)
    (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount -
      (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound)) ≤
      c + 2 * δ + ((D.targetDim : ℝ) - n) *
        (D.auxiliaryFormLogNormSqBound + D.auxiliaryScalarInverseNormSqHeightBound) := by
  -- Complete `y` to a basis by auxiliary forms `z` and take a twist for each prime.
  obtain ⟨θ, hθ⟩ := exists_isRegularFamily D
  obtain ⟨scalar, ⟨twistExponents, h_modulus⟩, β, h_transfer⟩ := D.exists_firstPathPeriodTransfer
  let γ := firstPathScalarRatio scalar
  obtain ⟨hγ_ne, -, hγ_norm, h_span⟩ :=
    span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer h_modulus h_transfer
  obtain ⟨n', z, hz, h_indep, h_card⟩ := exists_extend_basis_of_span_eq_top hy h_span
  have hz_aux (i : Fin n') : D.IsAuxiliaryForm γ D.auxiliaryFormLogNormSqBound (z i) := hz i
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ (z i) ∈ IntegralForm ι.place :=
    (hz_aux i).smul_lift_mem_integralForm ι ϑ hϑ
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt (z i) σ ≤ exp D.auxiliaryFormLogNormSqBound :=
    (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
  -- `|γ| ^ (-2)` is a power of `Nm Q` times `2 m² t` inverse ratios of Hecke values.
  have h_scalar : HeightLe D.auxiliaryScalarInverseNormSqHeightBound
      fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ := by
    refine ((hθ.heightLe_inv_rpow_mul_prod_turnRatio twistExponents).pow 2).mono le_rfl
      fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  have h_volume : HeightLe (D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound -
      D.mainAmount))
      fun ι : PrimePadicIso ↦ D.targetLattice.volume 1 / D.targetLattice.volume (θ ι) := by
    simp only [volume_targetLattice]
    exact heightLe_chainDeterminant_one_div hθ.toHasCoprimeModuliAndInverseRatioBounds fun j hj ↦
      heightLe_liftDeterminant_ratio hθ ⟨j, mem_Icc.1 hj⟩
  have h_nonneg : 0 ≤ c + 2 * δ + n' * (D.auxiliaryFormLogNormSqBound + D.auxiliaryScalarInverseNormSqHeightBound) +
      D.targetDim * (D.m * D.liftDeterminantRatioLogError + D.chainDeterminantRatioScalarLogBound -
      D.mainAmount) :=
    TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe injective_lift_targetLattice
      h_indep h_card hθ.coprime hc S hS he he_sum hγ_ne hz_int hz_short h_scalar h_volume
  have h_dim : (D.targetDim : ℝ) = n + n' := by exact_mod_cast h_card
  have h_missing : (D.targetDim : ℝ) - n = n' := by linarith
  rw [h_missing]
  linarith

end New.Data
