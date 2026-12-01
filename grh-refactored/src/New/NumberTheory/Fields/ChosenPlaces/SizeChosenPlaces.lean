module

public import New.Setting.AdmissibleDataCore
public import New.NumberTheory.Fields.DataExistence.ReductionDataExistence
public import New.NumberTheory.PrimeSums
public import New.Setting.CMConstants.VacuumCMConstants
public import Lib.CM.FiniteLattices
public import Lib.Weil.ThetaFunctionals.CanonicalTheta
public import New.NumberTheory.Zeros.PrimeError

/-!
# The archimedean norm of the chosen-place product

The squared norm of the image of the conjugate factor of `M` is `M`.
-/

@[expose] public section

noncomputable section

section SizeEstimates

namespace New.Data

open Nat ArithmeticFunction Finset Real NumberField NeZero Subgroup

variable {P : Parameters} (D : Data P)

/-- The integer `D.piMBar` of `K ⊆ ℂ` has norm `M = D.M`, so the image of its conjugate under any
automorphism `σ` of `ℂ` has squared absolute value `M`. -/
lemma norm_map_star_piMBar_sq (σ : ℂ ≃+* ℂ) : ‖σ (star (D.piMBar : P.K).val)‖ ^ 2 = D.M := by
  let ι : P.K →+* ℂ := σ.toRingHom.comp (ComplexEmbedding.conjugate P.K.val.toRingHom)
  have hι (z : P.K) : ι z = σ (star z.val) := rfl
  have h_norm : (D.piMBar : P.K) * star (D.piMBar : P.K) = D.M := by
    simpa [M] using congrArg (algebraMap (𝓞 P.K) P.K) D.piMBar_mul_star
  have h_conj : ‖ι (star (D.piMBar : P.K))‖ = ‖ι D.piMBar‖ := by simp
  calc ‖σ (star (D.piMBar : P.K).val)‖ ^ 2
    _ = ‖ι D.piMBar‖ * ‖ι (star (D.piMBar : P.K))‖ := by rw [h_conj, hι, sq]
    _ = D.M := by rw [← norm_mul, ← map_mul, h_norm, map_natCast, Complex.norm_natCast]

end New.Data

end SizeEstimates

end
